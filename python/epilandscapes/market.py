"""The market example: eight forecasting models for daily S&P 500 returns. Data: see data.py."""
import numpy as np
import pandas as pd
from scipy.cluster.hierarchy import dendrogram, linkage
from scipy.spatial.distance import squareform

from . import _core as core
from . import data
from .market_models import START, cdf, ewma_sd, garch, rolling_sd
from .output import BLACK, DARK, MID, plt
from .stats import entropy

NAMES = ["Gaussian, 1 year", "Gaussian, 4 years", "Weighted Gaussian", "Weighted Student-t", "GARCH Gaussian",
         "GARCH Student-t", "Asymmetric GARCH", "Past returns"]
EDGES = np.r_[-np.inf, np.arange(-8, 8.01, 0.25), np.inf]


def dictionary(r):
    """Probabilities of eight models over common return bins: array of day, model, bin."""
    x, n = r.to_numpy(), len(r)
    e = EDGES[None, 1:-1]
    col = lambda a: np.asarray(a)[START:, None]
    laws = [cdf(e, 0, col(rolling_sd(x, 250))), cdf(e, 0, col(rolling_sd(x, 1000))),
            cdf(e, 0, col(ewma_sd(x))), cdf(e, 0, col(ewma_sd(x)), 5.0)]
    for o, dist in ((0, "normal"), (0, "t"), (1, "t")):
        m, s, nu = garch(r, o, dist)
        laws.append(cdf(e, col(m), col(s), None if dist == "normal" else col(nu)))
    past = np.empty((n - START, e.shape[1]))
    for i in range(START, n):
        past[i - START] = np.searchsorted(np.sort(x[i - 1000:i]), e[0], side="right") / 1000
    laws.append(past)
    out = np.stack([np.diff(np.c_[np.zeros(n - START), c, np.ones(n - START)], axis=1) for c in laws], axis=1)
    out = np.maximum(out, 0) + 1e-5  # keeps every bin possible, so no model is excluded by one event
    return out / out.sum(axis=2, keepdims=True)


def run(out, memory=0.99):
    r = data.index_returns()
    q = dictionary(r)
    x = r.to_numpy()[START:]
    dates = r.index[START:]
    k = q.shape[1]
    hit = np.searchsorted(EDGES, x, side="left") - 1
    logp = np.log(q[np.arange(len(x)), :, hit])
    w = np.empty((len(x), k))
    score = np.zeros(k)
    for t in range(len(x)):  # weights used on day t rest on scores up to day t-1
        z = np.exp(score - score.max())
        w[t] = z / z.sum()
        score = memory * score + logp[t]
    dist = [core.hellinger(a, a) for a in q]
    div = np.array([core.component_diversity(d, p) for d, p in zip(dist, w)])
    equal = np.array([core.component_diversity(d, np.ones(k) / k) for d in dist])
    ent = np.array([entropy(p) for p in w])
    frame = pd.DataFrame(w, index=dates, columns=NAMES).assign(diversity=div, equal_weight=equal, entropy=ent)
    monthly = frame.resample("ME").mean()
    out.table("market_diversity", [dict(month=str(i.date()), **{c: float(v) for c, v in row.items()})
                                   for i, row in monthly.iterrows()])
    fig = plt.figure(figsize=(8.4, 7.4))
    grid = fig.add_gridspec(3, 2, height_ratios=[1.25, 1, 1])
    ax = fig.add_subplot(grid[0, :])
    faces, hatches = ["white", "0.85", "0.7", "0.55", "white", "0.85", "0.35", "0.95"], ["", "", "", "", "///", "\\\\\\", "", "..."]
    base = np.zeros(len(monthly))
    for j, name in enumerate(NAMES):
        top = base + monthly[name].to_numpy()
        ax.fill_between(monthly.index, base, top, facecolor=faces[j], hatch=hatches[j], edgecolor="0.2", lw=0.3, label=name)
        base = top
    ax.set(ylabel="Posterior weight", ylim=(0, 1), xlim=(dates[0], dates[-1]), title="(a) Weight of each model, monthly average")
    ax.legend(ncol=4, loc="upper center", bbox_to_anchor=(0.5, -0.12))
    ax = fig.add_subplot(grid[1, :])
    data.shade(ax)
    ax.plot(monthly.index, monthly["diversity"], color=BLACK, label="Component diversity (left)")
    ax.plot(monthly.index, monthly["equal_weight"], color=DARK, ls="--", lw=1, label="Same, equal weights (left)")
    ax.set(ylabel="Diversity", ylim=(0, None), xlim=(dates[0], dates[-1]), title="(b) Diversity of the forecasts in use")
    twin = ax.twinx()
    twin.plot(monthly.index, monthly["entropy"], color=MID, ls=":", label="Label entropy (right)")
    twin.set(ylabel="Entropy (nats)", ylim=(0, 2.2))
    twin.spines["right"].set_visible(True)
    h1, l1 = ax.get_legend_handles_labels()
    h2, l2 = twin.get_legend_handles_labels()
    ax.legend(h1 + h2, l1 + l2, loc="upper center", ncol=3)
    trees = {}
    axes = [fig.add_subplot(grid[2, 0]), fig.add_subplot(grid[2, 1])]
    for ax, (label, day) in zip(axes, (("(c) Calm: 30 June 2017", "2017-06-30"), ("(d) Crisis: 15 October 2008", "2008-10-15"))):
        i = dates.get_loc(pd.Timestamp(day))
        dendrogram(linkage(squareform(dist[i], checks=False), "single"), labels=NAMES, orientation="right", ax=ax,
                   color_threshold=0, above_threshold_color=BLACK, leaf_font_size=7)
        ax.set(title=label, xlabel="Hellinger distance at which models join", xlim=(0.62, 0))
        trees[day] = dict(diameter=float(dist[i].max()), equal_weight=float(equal[i]), diversity=float(div[i]))
    out.figure(fig, "market_diversity")
    in_crisis = np.zeros(len(dates), bool)
    for a, b in data.CRISES:
        in_crisis |= (dates >= a) & (dates <= b)
    total = logp.sum(axis=0)
    result = dict(sample=[str(dates[0].date()), str(dates[-1].date())], days=len(x), dates=trees,
                correlation_entropy_diversity=float(np.corrcoef(ent, div)[0, 1]),
                equal_weight_crisis=float(equal[in_crisis].mean()), equal_weight_other=float(equal[~in_crisis].mean()),
                diversity_crisis=float(div[in_crisis].mean()), diversity_other=float(div[~in_crisis].mean()),
                mean_weight=dict(zip(NAMES, map(float, w.mean(axis=0)))),
                mean_log_score=dict(zip(NAMES, map(float, total / len(x)))))
    out.json("market", result)
    return result
