"""The eight models of the market example in many markets.  python -m epilandscapes markets

The markets are chosen by rules on the data alone, fixed before any diversity was computed:
  1. the price floats: from the starting day on, fewer than 5% of changes are zero in every block of 1,000 days
     (the Danish krone is left out because it is tied to the euro, which is in the list);
  2. at least 5,000 days can be forecast, and no gap between days is longer than 14 days;
  3. depth is the rank by years of forecasts plus the rank by number of falls of 20% or more. The study in detail takes
     the four deepest equity indices, the three deepest currencies and the deepest commodity.
"""
import warnings
from concurrent.futures import ProcessPoolExecutor

import numpy as np
import pandas as pd
from scipy.stats import rankdata

from . import sources
from .market import NAMES
from .market_models import START, ewma_sd
from .output import BLACK, DARK, MID, plt
from .studies import partial_rank, prepare, quad, weights

SEED, BLOCK, TAKE = 20261230, 1000, {"Equity index": 4, "Currency": 3, "Commodity": 1}
TIED = {"Danish krone"}
SCALE = 0.7  # each series is scaled so that its first 1,000 changes have this standard deviation, close to the S&P 500


def floating(r):
    """The series from the first day after which every block of 1,000 days has fewer than 5% zero changes."""
    zero = (r.to_numpy() == 0).astype(float)
    if len(zero) < BLOCK:
        return r.iloc[:0]
    c = np.r_[0, zero.cumsum()]
    bad = np.flatnonzero((c[BLOCK:] - c[:-BLOCK]) / BLOCK >= 0.05)
    return r.iloc[bad[-1] + 1:] if len(bad) else r


def falls(r, size=0.2):
    """Separate falls of at least 20% from a peak; the next can start only after a rise of 20% from the trough."""
    count, peak, trough, down = 0, 1.0, 1.0, False
    for p in np.cumprod(1 + r.to_numpy() / 100):
        if down:
            trough = min(trough, p)
            if p >= trough * (1 + size):
                down, peak = False, p
        else:
            peak = max(peak, p)
            if p <= peak * (1 - size):
                down, trough, count = True, p, count + 1
    return count


def screen(series):
    rows = []
    for name, (kind, full) in series.items():
        r = floating(full)
        row = dict(market=name, kind=kind, available=str(full.index[0].date()), start="", end=str(full.index[-1].date()),
                   forecasts=max(0, len(r) - START), years=0.0, longest_gap=0, falls=0, passes=False, depth=np.nan)
        if len(r) > START:
            use = r.iloc[START:]
            row.update(start=str(use.index[0].date()), years=round((use.index[-1] - use.index[0]).days / 365.25, 1),
                       longest_gap=int(r.index.to_series().diff().dt.days.max()), falls=falls(use))
            row["passes"] = row["forecasts"] >= 5000 and row["longest_gap"] <= 14 and name not in TIED
        rows.append(row)
    t = pd.DataFrame(rows)
    ok = t.passes
    t.loc[ok, "depth"] = t[ok].years.rank() + t[ok].falls.rank()
    t["detail"] = False
    for kind, n in TAKE.items():
        t.loc[t[ok & (t.kind == kind)].sort_values(["depth", "years"], ascending=False).index[:n], "detail"] = True
    return t.sort_values(["passes", "depth", "years"], ascending=False).reset_index(drop=True)


def study(args):
    name, r, seed, days, block, draws = args
    scaled = r * SCALE / r.iloc[:START].std()
    with warnings.catch_warnings(record=True) as seen:  # raised when a fit ends on the limit where shocks to volatility last for ever
        warnings.simplefilter("always")
        logp, d, u = prepare(scaled)
    limit = sum("optimizer" in str(x.message) for x in seen)
    w = weights(logp, 0.99)
    vol = ewma_sd(scaled.to_numpy())[START:]
    f = pd.DataFrame(dict(diversity=quad(u, w)[:, 0], pair=quad(d, w)[:, 0], equal=u.mean((1, 2)), leader=w[:, 0].max(1),
                          volatility=vol / SCALE * r.iloc[:START].std()), index=r.index[START:])
    x, rows = r.to_numpy()[START:], []
    for t in range(0, len(x) - days, days):
        path = np.r_[0, np.cumsum(np.log1p(x[t:t + days] / 100))]
        rows.append((*f.iloc[t][["diversity", "equal", "volatility"]], (np.maximum.accumulate(path) - path).max()))
    z, n, rng = np.array(rows), len(rows), np.random.default_rng(seed)
    rank = lambda a, b: float(np.corrcoef(rankdata(a), rankdata(b))[0, 1])
    stats = {"equal_volatility": lambda k: rank(z[k, 1], z[k, 2]), "diversity_volatility": lambda k: rank(z[k, 0], z[k, 2]),
             "diversity_fall": lambda k: rank(z[k, 0], z[k, 3]),
             "diversity_fall_given_volatility": lambda k: partial_rank(z[k, 0], z[k, 3], z[k, 2]),
             "equal_fall_given_volatility": lambda k: partial_rank(z[k, 1], z[k, 3], z[k, 2])}
    picks = [((rng.integers(0, n, n // block + 1)[:, None] + np.arange(block)) % n).ravel()[:n] for _ in range(draws)]
    high = f.volatility >= f.volatility.quantile(0.95)
    out = dict(market=name, blocks=n, fits_at_limit=limit, fits=3 * r.index[START:].year.nunique(), diversity=float(f.diversity.mean()), pair=float(f.pair.mean()),
               equal=float(f.equal.mean()), leader=float(f.leader.mean()),
               diversity_stress=float(f.diversity[high].mean()), equal_stress=float(f.equal[high].mean()),
               diversity_other=float(f.diversity[~high].mean()), equal_other=float(f.equal[~high].mean()))
    # Stress against other days: blocks of 250 days are drawn whole, so one crisis counts about once.
    m, size = len(f), 250
    day = [((rng.integers(0, m, m // size + 1)[:, None] + np.arange(size)) % m).ravel()[:m] for _ in range(draws)]
    for key in ("equal", "diversity"):
        v, h = f[key].to_numpy(), high.to_numpy()
        gaps = [v[k][h[k]].mean() - v[k][~h[k]].mean() for k in day if h[k].any()]
        low, top = np.quantile(gaps, [0.025, 0.975])
        out.update({f"{key}_gap": float(v[h].mean() - v[~h].mean()), f"{key}_gap_low": float(low), f"{key}_gap_high": float(top)})
    for key, fun in stats.items():
        low, top = np.quantile([fun(k) for k in picks], [0.025, 0.975])
        out.update({key: fun(np.arange(n)), f"{key}_low": float(low), f"{key}_high": float(top)})
    out.update({f"weight: {m}": float(v) for m, v in zip(NAMES, w[:, 0].mean(0))})
    out.update({f"score: {m}": float(v) for m, v in zip(NAMES, logp.mean(0))})
    return out, f


def run(out, days=21, block=12, draws=1000):
    series = sources.returns(out.results.parent / "data")
    chosen = screen(series)
    out.table("markets_screen", chosen.to_dict("records"))
    names = list(chosen[chosen.passes].market)
    jobs = [(m, floating(series[m][1]), SEED + i, days, block, draws) for i, m in enumerate(names)]
    with ProcessPoolExecutor() as pool:
        done = list(pool.map(study, jobs))
    table = pd.DataFrame([d for d, _ in done])
    out.table("markets", table.to_dict("records"))
    monthly = pd.concat({d["market"]: f[["diversity", "equal", "volatility", "leader"]].resample("ME").mean() for d, f in done},
                        axis=0, names=["market", "month"]).dropna().reset_index()
    monthly["month"] = monthly.month.dt.strftime("%Y-%m-%d")
    out.table("markets_monthly", monthly.round(6).to_dict("records"))
    draw(out)


def forest(ax, t, keys, title, xlabel, styles):
    n = len(t)
    for j, (key, label) in enumerate(keys):
        y = -np.arange(n) - 0.36 * j + 0.18 * (len(keys) - 1)
        clear = (t[f"{key}_low"] > 0) | (t[f"{key}_high"] < 0)
        ax.hlines(y, t[f"{key}_low"], t[f"{key}_high"], color=BLACK if j == 0 else MID, lw=1, ls="-" if j == 0 else "--")
        ax.scatter(t[key], y, marker=styles[j], s=22, facecolor=np.where(clear, "black", "white"), edgecolor=BLACK, zorder=3, lw=0.8)
        ax.plot([], [], marker=styles[j], color=BLACK if j == 0 else MID, ls="-" if j == 0 else "--", mfc="white", mec=BLACK, ms=4.5, label=label)
    ax.axvline(0, color=BLACK, lw=0.7)
    ax.set(title=title, xlabel=xlabel, ylim=(-n + 0.3, 0.7))
    ax.set_yticks(-np.arange(n), t.market, fontsize=8)


def draw(out):
    read = lambda name: pd.read_csv(out.results / f"{name}.csv")
    chosen, t, monthly = read("markets_screen"), read("markets"), read("markets_monthly")
    monthly["month"] = pd.to_datetime(monthly.month)
    order = {"Equity index": 0, "Currency": 1, "Commodity": 2}
    kind = chosen.set_index("market")["kind"]
    t = t.assign(o=t.market.map(kind).map(order)).sort_values("o", kind="stable").reset_index(drop=True)

    use = chosen[chosen.forecasts > 0].reset_index(drop=True)
    fig, ax = plt.subplots(figsize=(8.6, 7))
    for i, r in use.iterrows():
        a, b = pd.Timestamp(r.start), pd.Timestamp(r.end)
        ax.barh(-i, (b - a).days, left=a, height=0.62, facecolor=("0.45" if r.detail else "0.8") if r.passes else "white",
                hatch="" if r.passes else "////", edgecolor=BLACK, lw=0.6)
        ax.text(b + pd.Timedelta(days=200), -i, f"{r.falls}", va="center", fontsize=7.5)
    ax.set_yticks(-np.arange(len(use)), use.market, fontsize=8)
    ax.set(title="Days with a forecast; the number counts falls of 20% or more", xlim=(pd.Timestamp("1952-01-01"), pd.Timestamp("2030-06-01")),
           ylim=(-len(use) + 0.3, 0.8))
    box = lambda **k: plt.Rectangle((0, 0), 1, 1, ec=BLACK, lw=0.6, **k)
    ax.legend([box(fc="0.45"), box(fc="0.8"), box(fc="white", hatch="////")], ["studied in detail", "studied", "left out by the rules"], loc="lower left")
    out.picture(fig, "markets_data", paper=True)

    names = list(chosen[chosen.detail].market)
    fig, axs = plt.subplots(4, 2, figsize=(10, 8.4), sharey=True)
    for ax, name in zip(axs.ravel(), names):
        m = monthly[monthly.market == name].set_index("month")
        hot = m.volatility >= m.volatility.quantile(0.95)
        for d in m.index[hot]:
            ax.axvspan(d - pd.offsets.MonthBegin(1), d, facecolor="0.85", lw=0, zorder=0)
        ax.plot(m.index, m["equal"], color=MID, ls="--", lw=0.8, label="Equal weights")
        ax.plot(m.index, m.diversity, color=BLACK, lw=1, label="Evidence weights")
        ax.set_title(name)
        ax.set_ylim(0, 0.25)
    for ax in axs[:, 0]:
        ax.set_ylabel("Diversity")
    axs[0, 0].legend(ncol=2, loc="upper left")
    out.picture(fig, "markets_paths", paper=True)

    fig, ax = plt.subplots(1, 2, figsize=(9.6, 6.6), sharey=True)
    forest(ax[0], t, [("equal_gap", "")], "(a) Equal weights: how far apart the models are", "Volatile days minus other days", "o")
    forest(ax[1], t, [("diversity_gap", "")], "(b) Evidence weights", "Volatile days minus other days", "o")
    out.picture(fig, "markets_stress", paper=True)

    fig, ax = plt.subplots(figsize=(7.6, 7.4))
    forest(ax, t, [("diversity_fall_given_volatility", "Evidence weights"), ("equal_fall_given_volatility", "Equal weights")],
           "Diversity and the largest fall in the next 21 days, given volatility", "Partial rank correlation", "os")
    ax.legend(loc="lower center", bbox_to_anchor=(0.5, -0.17), ncol=2)
    out.picture(fig, "markets_falls", paper=True)

    fig, ax = plt.subplots(figsize=(8.6, 6.8))
    faces, hatches = ["white", "0.85", "0.7", "0.55", "white", "0.85", "0.35", "0.95"], ["", "", "", "", "///", "\\\\\\", "", "..."]
    left = np.zeros(len(t))
    for j, name in enumerate(NAMES):
        v = t[f"weight: {name}"].to_numpy()
        ax.barh(-np.arange(len(t)), v, left=left, height=0.75, facecolor=faces[j], hatch=hatches[j], edgecolor="0.2", lw=0.5, label=name)
        left += v
    ax.set_yticks(-np.arange(len(t)), t.market, fontsize=8)
    ax.set(xlabel="Average evidence weight", xlim=(0, 1), ylim=(-len(t) + 0.4, 0.6))
    ax.legend(ncol=4, loc="upper center", bbox_to_anchor=(0.45, -0.09))
    out.picture(fig, "markets_weights")

    window = monthly[(monthly.month >= "2003-01-01") & (monthly.month <= "2015-12-31")]
    corr = {k: window.pivot(index="month", columns="market", values=k).corr(min_periods=100).reindex(t.market, axis=0).reindex(t.market, axis=1).to_numpy()
            for k in ("equal", "diversity")}
    n = len(t)
    both = np.where(np.tri(n, k=-1) > 0, corr["equal"], corr["diversity"])
    np.fill_diagonal(both, np.nan)
    fig, ax = plt.subplots(figsize=(8.2, 7))
    im = ax.imshow(both, cmap="Greys", vmin=0, vmax=1)
    ax.plot([-0.5, n - 0.5], [-0.5, n - 0.5], color=BLACK, lw=0.8)
    ax.set_xticks(range(n), t.market, rotation=90, fontsize=7.5)
    ax.set_yticks(range(n), t.market, fontsize=7.5)
    ax.set_title("Below the diagonal: equal weights. Above: evidence weights")
    fig.colorbar(im, ax=ax, label="Correlation of monthly diversity, 2003 to 2015", shrink=0.8)
    out.picture(fig, "markets_comovement")
    upper, eq = np.triu_indices(n, 1), {}
    for k, c in corr.items():
        eq[k] = dict(mean=float(np.nanmean(c[upper])), pairs=int(np.isfinite(c[upper]).sum()))

    peaks = []
    for name, m in monthly.groupby("market"):
        s = m.set_index("month")["equal"].copy()
        for rank in range(3):
            top = s.idxmax()
            peaks.append(dict(market=name, rank=rank + 1, month=str(top.date())[:7], equal=float(s[top])))
            s = s[abs((s.index - top).days) > 730]
    out.table("markets_peaks", peaks)
    p = pd.DataFrame(peaks)
    p["y"] = -p.market.map({m: i for i, m in enumerate(t.market)})
    p["x"] = pd.to_datetime(p.month)
    fig, ax = plt.subplots(figsize=(8.6, 6.4))
    for rank, mark, face in ((1, "o", "black"), (2, "s", "0.65"), (3, "^", "white")):
        q = p[p["rank"] == rank]
        ax.scatter(q.x, q.y, marker=mark, s=36, facecolor=face, edgecolor=BLACK, lw=0.8, label=("Highest", "Second", "Third")[rank - 1], zorder=3)
    ax.hlines(-np.arange(n), pd.Timestamp("1954-01-01"), pd.Timestamp("2027-01-01"), color="0.9", lw=0.6, zorder=0)
    for a, b in (("1987-10-01", "1988-01-31"), ("2008-09-01", "2009-03-31"), ("2020-02-15", "2020-05-31")):
        ax.axvspan(pd.Timestamp(a), pd.Timestamp(b), facecolor="0.8", lw=0, zorder=0)
    ax.set_yticks(-np.arange(n), t.market, fontsize=8)
    ax.set_title("Months in which the models were farthest apart (at least two years between them)")
    ax.legend(loc="upper left")
    out.picture(fig, "markets_peaks")

    count = lambda f: int(f.sum())
    clear = lambda k, sign: count(t[f"{k}_low"] > 0) if sign > 0 else count(t[f"{k}_high"] < 0)
    out.json("markets_summary", dict(
        candidates=len(chosen), studied=n, detail=names, forecasts=int(chosen[chosen.passes].forecasts.sum()),
        equal_higher_in_stress=count(t.equal_gap > 0), equal_higher_clear=clear("equal_gap", 1),
        diversity_lower_in_stress=count(t.diversity_gap < 0), diversity_lower_clear=clear("diversity_gap", -1),
        diversity_higher_clear=clear("diversity_gap", 1),
        falls_after_high=clear("diversity_fall_given_volatility", 1), falls_after_low=clear("diversity_fall_given_volatility", -1),
        falls_after_high_equal=clear("equal_fall_given_volatility", 1), falls_after_low_equal=clear("equal_fall_given_volatility", -1),
        comovement=eq, fits_at_limit=int(t.fits_at_limit.sum()), fits=int(t.fits.sum())))
