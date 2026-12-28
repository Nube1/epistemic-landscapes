"""Further studies for the landscapes paper: sampling error, periods and sensitivity in the market
example, and a comparison of measures on simulated dictionaries.  python -m epilandscapes studies"""
import numpy as np
import pandas as pd
from scipy.spatial.distance import cdist
from scipy.stats import rankdata

from . import _core as core
from . import data, market as example
from .market_models import START, ewma_sd
from .output import BLACK, DARK, MID, plt
from .stats import auc, entropy, kl

SEED = 20261229
PERIODS = [("2005 to 2006", "2005-01-01", "2006-12-31"), ("October 2007 to August 2008", "2007-10-09", "2008-08-31"),
           ("September to December 2008", "2008-09-01", "2008-12-31"), ("2012 to 2013", "2012-01-01", "2013-12-31"),
           ("2017", "2017-01-01", "2017-12-31"), ("19 February to 30 April 2020", "2020-02-19", "2020-04-30"),
           ("Whole sample", "1993-12-15", "2022-12-28")]


def weights(logp, memory, multiplier=None):
    """Weights on day t from scores up to day t-1. multiplier: one row of day weights per replicate."""
    m = np.ones((1, len(logp))) if multiplier is None else multiplier
    score, out = np.zeros((len(m), logp.shape[1])), np.empty((len(logp), len(m), logp.shape[1]), np.float32)
    for t in range(len(logp)):
        z = np.exp(score - score.max(1, keepdims=True))
        out[t] = z / z.sum(1, keepdims=True)
        score = memory * score + m[:, t, None] * logp[t]
    return out


def quad(u, w):
    """Diversity for every day and replicate from the distances between models."""
    return np.einsum("tbi,tij,tbj->tb", w, u, w, optimize=True)


def prepare(r, width=0.25):
    old, example.EDGES = example.EDGES, np.r_[-np.inf, np.arange(-8, 8 + width / 2, width), np.inf]
    try:
        q, edges = example.dictionary(r), example.EDGES
    finally:
        example.EDGES = old
    x = r.to_numpy()[START:]
    logp = np.log(q[np.arange(len(x)), :, np.searchsorted(edges, x, side="left") - 1])
    d = np.stack([core.hellinger(a, a) for a in q])
    return logp, d, np.stack([core.minimax(a) for a in d])


def partial_rank(a, b, c):
    a, b, c = (rankdata(v) - (len(v) + 1) / 2 for v in (a, b, c))
    res = lambda y: y - c * (y @ c) / (c @ c)
    return float(np.corrcoef(res(a), res(b))[0, 1])


def association(frame, r, logp, rng, days=21, block=12, draws=2000):
    """Diversity on every 21st day against what happened over the 21 days that follow."""
    x = r.to_numpy()[START:]
    vol = ewma_sd(r.to_numpy())[START:]
    rows = []
    for t in range(0, len(x) - days, days):
        path = np.cumsum(np.log1p(x[t:t + days] / 100))
        c = np.corrcoef(logp[t:t + days].T)
        rows.append((frame["diversity"].iloc[t], frame["equal"].iloc[t], vol[t],
                     float((np.maximum.accumulate(np.r_[0, path]) - np.r_[0, path]).max()),
                     float(c[np.triu_indices(len(c), 1)].mean())))
    z, out = np.array(rows), {}
    for i, a in enumerate(("evidence_weighted", "equal_weighted")):
        for j, b in ((3, "drawdown"), (4, "score_correlation")):
            stat = lambda k: (float(np.corrcoef(rankdata(z[k, i]), rankdata(z[k, j]))[0, 1]),
                              partial_rank(z[k, i], z[k, j], z[k, 2]))
            n = len(z)
            boot = np.array([stat(((rng.integers(0, n, n // block + 1)[:, None] + np.arange(block)) % n).ravel()[:n])
                             for _ in range(draws)])
            est = stat(np.arange(n))
            out[f"{a}_{b}"] = {name: [est[m], *np.quantile(boot[:, m], [0.025, 0.975]).tolist()]
                               for m, name in enumerate(("rank", "rank_given_volatility"))}
    return dict(observations=len(z), **out)


def market(out, replicates=400, block=20):
    rng = np.random.default_rng(SEED)
    r = data.index_returns()
    dates = r.index[START:]
    logp, d, u = prepare(r)
    k = logp.shape[1]
    w = weights(logp, 0.99)
    div, pair = quad(u, w)[:, 0], quad(d, w)[:, 0]
    equal = u.mean((1, 2))
    # Block multiplier bootstrap: each block of 20 days of scores receives an exponential weight with mean one.
    n = len(dates)
    mult = np.repeat(rng.exponential(size=(replicates, n // block + 1)), block, axis=1)[:, :n]
    boot = quad(u, weights(logp, 0.99, mult))
    low, high = np.quantile(boot, [0.025, 0.975], axis=1)
    frame = pd.DataFrame(dict(diversity=div, pair=pair, equal=equal, low=low, high=high), index=dates)
    masks = {name: np.asarray((dates >= a) & (dates <= b)) for name, a, b in PERIODS}
    interval = lambda v: np.quantile(v, [0.025, 0.975]).tolist()
    periods = {name: dict(days=int(m.sum()), diversity=float(div[m].mean()), interval=interval(boot[m].mean(0)),
                          pair=float(pair[m].mean()), equal=float(equal[m].mean()),
                          leader=float(w[m, 0].max(1).mean())) for name, m in masks.items()}
    crisis = masks["September to December 2008"]
    contrast = {name: dict(difference=float(div[crisis].mean() - div[masks[name]].mean()),
                           interval=interval(boot[crisis].mean(0) - boot[masks[name]].mean(0)))
                for name in ("2005 to 2006", "2012 to 2013", "2017")}
    points = {}
    for day in ("2008-10-15", "2017-06-30"):
        t = dates.get_loc(pd.Timestamp(day))
        points[day] = dict(diversity=float(div[t]), low=float(low[t]), high=float(high[t]), equal=float(equal[t]))
    # Sensitivity: leave one model out, other memories, other bins.
    base = lambda v: dict(whole=float(v.mean()), crisis=float(v[crisis].mean()), correlation=float(np.corrcoef(v, div)[0, 1]))
    sens = {"Main setting": base(div)}
    for j, name in enumerate(example.NAMES):
        keep = [i for i in range(k) if i != j]
        u2 = np.stack([core.minimax(a[np.ix_(keep, keep)]) for a in d])
        sens[f"Without {name}"] = base(quad(u2, weights(logp[:, keep], 0.99))[:, 0])
    for memory in (0.97, 0.995):
        sens[f"Discount {memory}"] = base(quad(u, weights(logp, memory))[:, 0])
    for width in (0.125, 0.5):
        lp, _, u2 = prepare(r, width)
        sens[f"Bins of {width}"] = base(quad(u2, weights(lp, 0.99))[:, 0])
    # Other learning rules: evidence at half and double strength, and the ranked probability score with its
    # strength set so that the largest weight has the same average as in the main setting.
    for power in (0.5, 2):
        sens[f"Evidence to the power {power}"] = base(quad(u, weights(power * logp, 0.99))[:, 0])
    q, x = example.dictionary(r), r.to_numpy()[START:]
    below = np.arange(q.shape[2])[None] >= np.searchsorted(example.EDGES, x, side="left")[:, None] - 1
    rps = 0.25 * ((q.cumsum(2) - below[:, None]) ** 2).sum(2)
    target, lo, hi = w[:, 0].max(1).mean(), 0.01, 100.0
    for _ in range(25):
        eta = np.sqrt(lo * hi)
        w2 = weights(-eta * rps, 0.99)
        lo, hi = (eta, hi) if w2[:, 0].max(1).mean() < target else (lo, eta)
    v = quad(u, w2)[:, 0]
    sens["Ranked probability score"] = dict(**base(v), strength=float(eta), calm=float(v[masks["2005 to 2006"]].mean()))
    top = frame["equal"].idxmax()
    monthly = frame.resample("ME").mean()
    out.table("market_band", [dict(month=str(i.date()), **{c: float(v) for c, v in row.items()}) for i, row in monthly.iterrows()])
    fig, ax = plt.subplots(figsize=(8, 3.3))
    data.shade(ax)
    ax.fill_between(monthly.index, monthly["low"], monthly["high"], facecolor="white", edgecolor=MID, hatch="//////", lw=0.4,
                    label="95% band")
    ax.plot(monthly.index, monthly["diversity"], color=BLACK, label="Component diversity")
    ax.plot(monthly.index, monthly["pair"], color=DARK, ls=":", lw=1.1, label="Mean pairwise distance")
    ax.set(ylabel="Diversity, evidence weights", ylim=(0, None), xlim=(dates[0], dates[-1]))
    ax.legend(ncol=3, loc="upper center")
    out.figure(fig, "market_band")
    order = np.argsort(-monthly["equal"].to_numpy())[:5]
    return dict(replicates=replicates, block=block, periods=periods, contrast=contrast, points=points, sensitivity=sens,
                equal_weight_peak=dict(day=str(top.date()), value=float(frame["equal"].max()),
                                       top_months=[[str(monthly.index[i].date()), float(monthly["equal"].iloc[i])] for i in order]),
                association=association(frame, r, logp, rng))


# ---------------------------------------------------------------- comparison of measures
def measures(q, w):
    d = core.hellinger(q, q)
    z = np.r_[core.mst_edges(d), 1.0]
    return [core.component_diversity(d, w), float(w @ d @ w), entropy(w), entropy(z / z.sum()), float(core.mst_edges(d).sum())]


MEASURES = ["Component diversity", "Mean pairwise distance", "Label entropy", "Truncated bar entropy", "Total bar length"]


def comparison(out, replicates=1000, sizes=(10, 20, 50, 100, 200, 500, 1000)):
    """Same dictionary and same set of weights in both regimes; only the place of the heavy weights differs."""
    rng = np.random.default_rng(SEED + 1)
    base = np.array([[0.4, 0.3, 0.2, 0.1], [0.1, 0.4, 0.3, 0.2], [0.2, 0.1, 0.3, 0.4]])
    side = np.linspace(-1, 1, 4)[:, None] * np.array([1, -1, 1, -1]) * 0.02
    clusters = (base[:, None] + side[None]).reshape(12, 4)
    s = np.linspace(0, 1, 12)[:, None]
    chain = (1 - s) * np.array([0.55, 0.25, 0.15, 0.05]) + s * np.array([0.05, 0.15, 0.25, 0.55])
    # Positions listed so that the first four (heavy) models are spread out or close together.
    spread = {"Separate groups": [0, 4, 8, 1, 5, 9, 2, 6, 10, 3, 7, 11], "Chain of models": [0, 11, 4, 7, 2, 9, 1, 10, 3, 8, 5, 6]}
    close = {"Separate groups": list(range(12)), "Chain of models": [4, 5, 6, 7, 3, 8, 2, 9, 1, 10, 0, 11]}
    rows = []
    for name, laws in (("Separate groups", clusters), ("Chain of models", chain)):
        for n in sizes:
            draws = {"spread": [], "close": []}
            for _ in range(replicates):
                heavy = np.r_[rng.dirichlet(np.ones(4) * 5) * 0.9, rng.dirichlet(np.ones(8) * 5) * 0.1]
                for regime, order in (("spread", spread[name]), ("close", close[name])):
                    w = np.empty(12)
                    w[order] = heavy
                    q = np.stack([(rng.multinomial(n, p) + 0.5) / (n + 2) for p in laws])
                    draws[regime].append(measures(q, w))
            a, b = np.array(draws["spread"]), np.array(draws["close"])
            for j, m in enumerate(MEASURES):
                cut = np.quantile(a[:, j], 0.05)  # a low value signals monoculture; 5% false alarms
                rows.append(dict(dictionary=name, observations=n, measure=m, auc=auc(-a[:, j], -b[:, j]),
                                 power=float(np.mean(b[:, j] < cut))))
    out.table("comparison", rows)
    styles = [dict(color=BLACK, ls="-", marker="o"), dict(color=DARK, ls="--", marker="s"), dict(color=MID, ls=":", marker="^"),
              dict(color=MID, ls="-.", marker="x"), dict(color=BLACK, ls=(0, (1, 3)), marker="+")]
    fig, ax = plt.subplots(1, 2, figsize=(8, 3.5), sharey=True)
    for i, name in enumerate(("Separate groups", "Chain of models")):
        for m, st in zip(MEASURES, styles):
            pts = [z for z in rows if z["dictionary"] == name and z["measure"] == m]
            ax[i].semilogx([z["observations"] for z in pts], [z["power"] for z in pts], ms=3.5, lw=1.1, label=m, **st)
        ax[i].set(xlabel="Observations per model", title=f"({'ab'[i]}) {name}", ylim=(-0.03, 1.03))
    ax[0].set_ylabel("Share of monocultures detected")
    fig.legend(*ax[0].get_legend_handles_labels(), ncol=3, loc="upper center", bbox_to_anchor=(0.5, 0.02))
    out.figure(fig, "comparison")
    return rows


def selection(out, steps=60):
    """Diversity along the expected path when evidence overturns a wrong incumbent."""
    laws = np.array([[0.9, 0.1], [0.7, 0.3], [0.99, 0.01]])
    u, loss = core.minimax(core.hellinger(laws, laws)), kl(laws[0], laws)
    rows = []
    for n in range(steps + 1):
        w = np.array([0.1, 0.1, 0.8]) * np.exp(-n * loss)
        w /= w.sum()
        rows.append(dict(observations=n, true_model=float(w[0]), other=float(w[1]), incumbent=float(w[2]),
                         diversity=float(w @ u @ w)))
    out.table("selection", rows)
    x = [z["observations"] for z in rows]
    fig, ax = plt.subplots(1, 2, figsize=(8, 3))
    ax[0].plot(x, [z["true_model"] for z in rows], color=BLACK, label="True model")
    ax[0].plot(x, [z["incumbent"] for z in rows], color=DARK, ls="--", label="Incumbent")
    ax[0].plot(x, [z["other"] for z in rows], color=MID, ls=":", label="Third model")
    ax[0].set(xlabel="Observations", ylabel="Weight", ylim=(0, 1), title="(a) Expected path of the weights")
    ax[0].legend()
    ax[1].plot(x, [z["diversity"] for z in rows], color=BLACK)
    ax[1].set(xlabel="Observations", ylabel="Component diversity", ylim=(0, None), title="(b) Diversity on that path")
    out.figure(fig, "selection")
    top = max(rows, key=lambda z: z["diversity"])
    return dict(start=rows[0], peak=top, end=rows[-1])


def jump_scale(replicates=1000, n=50):
    """Median loop statistic with and without the scaling that equates the variances."""
    rng = np.random.default_rng(SEED + 2)

    def norm(x):
        cloud = np.column_stack([x[2:], x[1:-1], x[:-2]])
        return core.h1_landscape_norm(cdist(cloud, cloud))

    rows = []
    for _ in range(replicates):
        z = rng.normal(size=n)
        y = z + 6 * rng.choice([-1, 0, 1], size=n, p=[0.025, 0.95, 0.025])
        rows.append([norm(v) for v in (z, z / np.sqrt(2.8), y / np.sqrt(2.8), y)])
    return dict(zip(("gaussian", "gaussian_shrunk", "jumps_equal_variance", "jumps_unscaled"), np.median(rows, axis=0).tolist()),
                predicted_ratio=2.8 ** -0.75)


def run(out):
    result = dict(seed=SEED, market=market(out), comparison=comparison(out), selection=selection(out), jump_scale=jump_scale())
    out.json("studies", result)
    return result
