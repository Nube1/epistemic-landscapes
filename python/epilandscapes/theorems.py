"""One numerical study for each theorem: how close does the bound come to what happens?
Random models and weights, fixed seeds.  python -m epilandscapes theorems   (graphs in analysis/figures)
These are checks and illustrations. The proofs are in paper/supplement.tex and lean/."""
import numpy as np
from matplotlib.patches import Patch
from scipy.optimize import linear_sum_assignment

from . import _core as core
from .output import BLACK, DARK, LIGHT, LINES, MID, plt
from .stats import kl

SEED = 20261231
hell = lambda p, q: core.hellinger(np.atleast_2d(p), np.atleast_2d(q))
quad = lambda w, u: float(w @ u @ w)


def envelope(s, eps):
    """Theorem 16: the largest probability of an event that has probability s under a law within eps."""
    return np.sin(np.minimum(np.pi / 2, np.arcsin(np.sqrt(s)) + np.arccos(1 - np.asarray(eps) ** 2))) ** 2


def diagram(d, f, delta):
    """Degree-zero diagram of the adequacy filtration: finite bars, and one birth per component."""
    bars, _ = core.h0_lower_star(d, f, delta)
    births, left = [], set(range(len(f)))
    while left:
        group, stack = set(), [min(left)]
        while stack:
            i = stack.pop()
            if i not in group:
                group.add(i)
                stack += [j for j in left if d[i, j] <= delta and j not in group]
        births.append(min(f[i] for i in group))
        left -= group
    return np.asarray(bars).reshape(-1, 2), np.sort(births)


def bottleneck(a, b):
    """Bottleneck distance of two diagrams on one complex. Essential bars are matched in order of birth."""
    (x, ex), (y, ey) = a, b
    n, m = len(x), len(y)
    top = float(np.abs(ex - ey).max())
    if n + m == 0:
        return top
    cost = np.zeros((n + m, n + m))
    if n and m:
        cost[:n, :m] = np.abs(x[:, None] - y[None]).max(2)
    if n:
        cost[:n, m:] = (np.diff(x) / 2)
    if m:
        cost[n:, :m] = (np.diff(y) / 2).T
    levels = np.unique(cost)
    lo, hi = 0, len(levels) - 1
    while lo < hi:  # smallest level at which a perfect matching exists
        mid = (lo + hi) // 2
        bad = (cost > levels[mid]).astype(float)
        i, j = linear_sum_assignment(bad)
        lo, hi = (lo, mid) if bad[i, j].sum() == 0 else (mid + 1, hi)
    return max(top, float(levels[lo]))


def panels(n=2, size=(8, 3.3), **kw):
    fig, ax = plt.subplots(1, n, figsize=size, **kw)
    return fig, np.atleast_1d(ax)


def selection(rng, out):
    """Theorem 1. The gap is constant in one design and random, of either sign, in the other."""
    p, a, b, n, runs = 0.65, 0.65, 0.45, 2000, 4000
    up, down = np.log(a / b), np.log((1 - a) / (1 - b))
    B = max(abs(up), abs(down))
    x = rng.random((runs, n)) < p
    fixed = np.cumsum(np.where(x, up, down), 1)
    g = p * up + (1 - p) * down
    # The law of day t depends on the day before: after a success the truth is .75, after a failure .45.
    y, gap, last = np.empty((runs, n)), np.empty((runs, n)), np.ones(runs, bool)
    for t in range(n):
        law = np.where(last, 0.75, 0.45)
        last = rng.random(runs) < law
        y[:, t], gap[:, t] = np.where(last, up, down), law * up + (1 - law) * down
    varying, drift = np.cumsum(y, 1), np.cumsum(gap, 1)
    fig, ax = panels()
    steps, room = np.arange(1, n + 1), lambda alpha: B * np.sqrt(2 * np.arange(1, n + 1) * np.log(1 / alpha))
    for path in fixed[:25]:
        ax[0].plot(steps, path, color=LIGHT, lw=0.5)
    ax[0].plot([], [], color=LIGHT, label="25 simulated paths")
    ax[0].plot(steps, np.quantile(fixed, 0.05, 0), **LINES[1], label="5% of paths lie below")
    ax[0].plot(steps, g * steps - room(0.05), **LINES[0], label="Bound of Theorem 1, 95%")
    ax[0].axhline(0, color=MID, lw=0.6)
    ax[0].set(title="(a) Log odds of the true model", xlabel="Observations", ylabel="Gain in log odds")
    ax[0].legend()
    found = {}
    for k, (name, dev) in enumerate((("constant gap", fixed - g * steps), ("random gap", varying - drift))):
        ax[1].plot(steps, -np.quantile(dev, 0.05, 0), **LINES[k + 1], label=f"Found, {name}")
        found[name] = dict(share_below_bound=float((dev[:, -1] < -room(0.05)[-1]).mean()), allowed=0.05,
                           used=float(-np.quantile(dev[:, -1], 0.05) / room(0.05)[-1]))
    ax[1].plot(steps, room(0.05), **LINES[0], label="Allowed by the theorem")
    ax[1].set(title="(b) Shortfall below the expected path", xlabel="Observations", ylabel="Shortfall, 5% level")
    ax[1].legend()
    found["days with a negative gap"] = float((gap < 0).mean())
    out.picture(fig, "theorem01_selection")
    return found


def stability(rng, out, runs=3000):
    """Theorem 2, Corollary 3 and Proposition 6 on random dictionaries of 12 models."""
    e, move, div, before, after = [], [], [], [], []
    for _ in range(runs):
        q, p = rng.dirichlet(np.ones(3), 12), rng.dirichlet(np.ones(3) * 2)
        mix = rng.uniform(0, 0.6)
        r = (1 - mix) * p + mix * rng.dirichlet(np.ones(3) * 2)
        d = core.hellinger(q, q)
        delta = np.quantile(d[np.triu_indices(12, 1)], 0.2)
        x, y = (diagram(d, hell(z, q)[0], delta) for z in (p, r))
        e.append(hell(p, r)[0, 0])
        move.append(bottleneck(x, y))
        div.append(float(kl(p, r)))
        one, two = (np.sort(np.diff(z[0]).ravel())[::-1] for z in (x, y))
        for i, length in enumerate(one):
            if length > 0.02:
                before.append((e[-1] / length, (two[i] if i < len(two) else 0) / length))
    e, move, div, bars = map(np.array, (e, move, div, before))
    fig, ax = panels(3, (10.5, 3.4))
    ax[0].plot(e, move, ".", color=MID, ms=2, label="3,000 random cases")
    ax[0].plot([0, e.max()], [0, e.max()], **LINES[0], label="Bound of Theorem 2")
    ax[0].set(title="(a) Movement of the diagram", xlabel="Hellinger distance between data laws", ylabel="Bottleneck distance")
    s = np.linspace(0, 1.2, 200)
    ax[1].plot(div, e, ".", color=MID, ms=2, label="Random cases")
    ax[1].plot(s, np.sqrt(1 - np.exp(-s / 2)), **LINES[0], label="First bound")
    ax[1].plot(s, np.sqrt(s / 2), **LINES[1], label="Second bound")
    ax[1].set(title="(b) Hellinger distance and KL divergence", xlabel="KL divergence", ylabel="Hellinger distance", xlim=(0, 1.2),
              ylim=(0, 0.8))
    ax[2].plot(bars[:, 0], bars[:, 1], ".", color=MID, ms=2, label="Bars longer than .02")
    ax[2].plot([0, 0.5, 1.5], [1, 0, 0], **LINES[0], label="Floor of Proposition 6")
    ax[2].set(title="(c) How much of a bar survives", xlabel="Movement of data law / length of bar", ylabel="Length after / length before",
              xlim=(0, 1.5), ylim=(-0.05, 2.5))
    for x in ax:
        x.legend(loc="upper left" if x is not ax[2] else "upper right")
    out.picture(fig, "theorem02_stability")
    live = e > 0.01
    floor = np.maximum(0, 1 - 2 * bars[:, 0])
    return dict(cases=runs, bars=len(bars), ratio=(move / e)[live].tolist(), kl_ratio=(e / np.sqrt(1 - np.exp(-div / 2)))[live].tolist(),
                broken=int((move > e + 1e-12).sum() + (bars[:, 1] < floor - 1e-9).sum()))


def layers(u):
    cuts = np.unique(np.r_[0.0, u.ravel(), 1.0])
    for low, high in zip(cuts[:-1], cuts[1:]):
        yield high - low, np.unique(u <= low + 1e-14, axis=0).astype(float)


def identities(rng, out, runs=1000):
    """The exact formulas, each computed in two unrelated ways."""
    err = {k: [] for k in ("Death time (Prop. 5)", "Integral form (Thm 8)", "Copies (Thm 8)", "Merge tree (Thm 10)",
                           "Covariance (Thm 11)", "Finite change (Thm 11)", "Concavity (Thm 13)", "Two models (Thm 14)",
                           "Pooled error (Prop. 18)")}
    nodes, mass = np.polynomial.legendre.leggauss(60)
    nodes, mass = (nodes + 1) / 2, mass / 2
    for _ in range(runs):
        k = int(rng.integers(3, 9))
        q, p, w, v, t = rng.dirichlet(np.ones(4), k), rng.dirichlet(np.ones(4)), *rng.dirichlet(np.ones(k), 2), rng.uniform()
        d = core.hellinger(q, q)
        u = core.minimax(d)
        add = lambda name, x: err[name].append(abs(float(x)))
        f, delta = hell(p, q)[0], np.quantile(d[np.triu_indices(k, 1)], 0.6)
        path = np.maximum(np.where(d <= delta, 0, np.inf), np.maximum(f[:, None], f[None]))
        path = np.minimum(path, 1e9)
        for m in range(k):
            path = np.minimum(path, np.maximum(path[:, m, None], path[None, m]))
        death = [min((path[i, j] for j in range(k) if f[j] < f[i]), default=1e9) for i in range(k)]
        mine = sorted((f[i], death[i]) for i in range(k) if death[i] < 1e9 and death[i] > f[i] + 1e-12)
        theirs = sorted(map(tuple, np.asarray(core.h0_lower_star(d, f, delta)[0]).reshape(-1, 2)))
        add("Death time (Prop. 5)", np.abs(np.array(mine) - np.array(theirs)).max() if mine and len(mine) == len(theirs)
            else float(len(mine) != len(theirs)))
        parts = list(layers(u))
        add("Integral form (Thm 8)", sum(h * (1 - ((g @ w) ** 2).sum()) for h, g in parts) - quad(w, u))
        old = np.r_[np.arange(k), 0]
        w2 = np.r_[w[0] * t, w[1:], w[0] * (1 - t)]
        add("Copies (Thm 8)", quad(w2, core.minimax(core.hellinger(q[old], q[old]))) - quad(w, u))
        add("Merge tree (Thm 10)", core.component_diversity(d, w) - quad(w, u))
        z = rng.normal(size=k)
        tilt = lambda s: (lambda a: a / a.sum())(w * np.exp(s * (z - z.max())))
        total = 0.0
        for s, h in zip(nodes, mass):
            x = tilt(s)
            total += 2 * h * (x @ (z * (u @ x)) - (x @ z) * (x @ u @ x))
        add("Covariance (Thm 11)", total - quad(tilt(1), u) + quad(w, u))
        square = sum(h * ((g @ (v - w)) ** 2).sum() for h, g in parts)
        add("Finite change (Thm 11)", 2 * (v - w) @ u @ w - square - quad(v, u) + quad(w, u))
        add("Concavity (Thm 13)", quad(t * w + (1 - t) * v, u) - t * quad(w, u) - (1 - t) * quad(v, u) - t * (1 - t) * square)
        h, two = rng.normal() * 2, np.array([[0.95, 0.05], [0.05, 0.95]])
        x, dist = 1 / (1 + np.exp(-h)), hell(two[0], two[1])[0, 0]
        add("Two models (Thm 14)", core.component_diversity(core.hellinger(two, two), np.array([x, 1 - x])) - dist / (2 * np.cosh(h / 2) ** 2))
        a, s = q[:, :2].sum(1), p[:2].sum()
        spread = 0.5 * sum(w[i] * w[j] * (a[i] - a[j]) ** 2 for i in range(k) for j in range(k))
        add("Pooled error (Prop. 18)", w @ (a - s) ** 2 - (w @ a - s) ** 2 - spread)
    fig, ax = panels(1, (7.5, 3.6))
    names = list(err)[::-1]
    ax[0].boxplot([np.log10(np.maximum(err[n], 1e-18)) for n in names], vert=False, whis=(0, 100), widths=0.55,
                  patch_artist=True, boxprops=dict(facecolor=LIGHT), medianprops=dict(color=BLACK))
    ax[0].set_yticks(range(1, len(names) + 1), names)
    ax[0].axvline(np.log10(2.2e-16), color=BLACK, ls="--", lw=1)
    ax[0].text(np.log10(2.2e-16) + 0.1, len(names) + 0.62, "rounding unit of the computer", fontsize=8, va="bottom")
    ax[0].set(xlabel="Difference between the two computations, power of ten (-18: none)", xlim=(-18.3, -13.9))
    out.picture(fig, "identities")
    return {n: dict(cases=runs, largest=float(max(v))) for n, v in err.items()}


def direction(rng, out):
    """Theorem 11. Leader and two rivals, one at distance u- and one at u+ from the leader."""
    ratio, lead = np.linspace(0.05, 1, 39), np.linspace(0.02, 0.98, 49)
    share = np.zeros((len(lead), len(ratio)))
    for j, x in enumerate(ratio):
        u = np.array([[0, x, 1], [x, 0, 1], [1, 1, 0]])
        for i, a in enumerate(lead):
            rest = rng.uniform(size=400)
            w = np.c_[np.full(400, a), (1 - a) * rest, (1 - a) * (1 - rest)]
            z = np.c_[np.zeros(400), -rng.exponential(size=(400, 2)) * 10 ** rng.uniform(-3, 0.5, (400, 2))]
            n = w * np.exp(z)
            n /= n.sum(1, keepdims=True)
            share[i, j] = ((n @ u * n).sum(1) - (w @ u * w).sum(1) > 1e-15).mean()
    fig, ax = panels(2, (8.4, 3.5))
    im = ax[0].pcolormesh(ratio, lead, share, cmap="Greys", vmin=0, vmax=1, shading="nearest", rasterized=True)
    fig.colorbar(im, ax=ax[0], label="Share of cases in which diversity rises")
    ax[0].plot(ratio, 1 / (1 + ratio), **LINES[0], lw=2, label="Threshold of Theorem 11")
    ax[0].set(title="(a) When a gain by the leader raises diversity", xlabel="Nearest / farthest distance from the leader",
              ylabel="Weight of the leader")
    ax[0].legend(loc="upper right", framealpha=1, frameon=True)
    s, rows = np.linspace(0, 14, 300), []
    for k, (start, name) in enumerate((((0.10, 0.10, 0.80), "from .10"), ((0.40, 0.10, 0.50), "from .40"), ((0.70, 0.10, 0.20), "from .70"))):
        u, w = np.array([[0, 0.3, 0.6], [0.3, 0, 0.6], [0.6, 0.6, 0]]), np.array(start)
        x = w * np.exp(np.outer(s, [0, -0.5, -0.3]))
        x /= x.sum(1, keepdims=True)
        ax[1].plot(s, (x @ u * x).sum(1), **LINES[k], label=f"Leader starts {name}")
    ax[1].set(title="(b) Diversity as evidence builds up", xlabel="Evidence", ylabel="Component diversity")
    ax[1].legend()
    out.picture(fig, "theorem11_direction")
    above = lead[:, None] >= 1 / (1 + ratio[None])
    return dict(cases=int(share.size * 400), rises_above_threshold=float(share[above].max()),
                share_below=float(share[~above].mean()))


def changes(rng, out, runs=4000):
    """Theorems 9, 10 and 12: change in diversity against its bound."""
    nine, twelve, ten = [], [], []
    for _ in range(runs):
        k = int(rng.integers(3, 9))
        q, w = rng.dirichlet(np.ones(4), k), rng.dirichlet(np.ones(k))
        a, b = 10 ** rng.uniform(-3, -0.3, 2)
        q2, w2 = (1 - a) * q + a * rng.dirichlet(np.ones(4), k), (1 - b) * w + b * rng.dirichlet(np.ones(k))
        d, d2 = core.hellinger(q, q), core.hellinger(q2, q2)
        one = core.component_diversity(d, w)
        nine.append((2 * max(hell(x, y)[0, 0] for x, y in zip(q, q2)) + np.abs(w - w2).sum(), abs(one - core.component_diversity(d2, w2))))
        ten.append((d.max() * (1 - w @ w), one))
        # Two copies of every model, moved a little, and a newcomer of weight zeta that has no counterpart.
        old, zeta = np.repeat(np.arange(k), 2), rng.uniform(0, 0.2)
        q3 = np.r_[(1 - a) * q[old] + a * rng.dirichlet(np.ones(4), 2 * k), rng.dirichlet(np.ones(4), 1)]
        d3 = core.hellinger(q3, q3)
        home = np.r_[old, int(np.argmin(hell(q3[-1], q)[0]))]
        xi = np.abs(d[np.ix_(home, home)] - d3).max()
        w3 = np.r_[(w[:, None] * rng.dirichlet(np.ones(2), k)).ravel() * (1 - zeta), zeta]
        # The newcomer stands with its nearest old model; the weight that moves there is at most zeta.
        near = np.bincount(home, w3, k)
        moved = 0.5 * np.abs(near - w).sum()
        twelve.append((min(1, xi + 2 * moved - moved ** 2), abs(one - core.component_diversity(d3, w3))))
    nine, ten, twelve = map(np.array, (nine, ten, twelve))
    fig, ax = panels(3, (10.5, 3.4))
    for x, z, title, lab in ((ax[0], nine, "(a) Theorem 9: models and weights move", "Change in diversity"),
                             (ax[1], twelve, "(b) Theorem 12: models are replaced", "Change in diversity"),
                             (ax[2], ten, "(c) Theorem 10: largest possible value", "Component diversity")):
        x.plot(z[:, 0], z[:, 1], ".", color=MID, ms=1.5, label="4,000 random cases")
        x.plot([0, z[:, 0].max()], [0, z[:, 0].max()], **LINES[0], label="Bound")
        x.set(title=title, xlabel="Bound", ylabel=lab)
        x.legend(loc="upper left")
    out.picture(fig, "theorem09_12_changes")
    rel = lambda z: (z[:, 1] / z[:, 0]).tolist()
    return dict(cases=runs, nine=rel(nine), ten=rel(ten), twelve=rel(twelve),
                broken=int(sum((z[:, 1] > z[:, 0] + 1e-12).sum() for z in (nine, ten, twelve))))


def concavity(out):
    """Theorem 13 on three models."""
    q = np.array([[0.7, 0.2, 0.1], [0.55, 0.3, 0.15], [0.1, 0.2, 0.7]])
    d = core.hellinger(q, q)
    u = core.minimax(d)
    n = 160
    pts = np.array([(i, j, n - i - j) for i in range(n + 1) for j in range(n + 1 - i)]) / n
    val = (pts @ u * pts).sum(1)
    x, y = pts[:, 1] + pts[:, 2] / 2, pts[:, 2] * np.sqrt(3) / 2
    fig, ax = panels(2, (8.4, 3.5))
    c = ax[0].tricontourf(x, y, val, levels=10, cmap="Greys")
    ax[0].tricontour(x, y, val, levels=10, colors="black", linewidths=0.4)
    best = pts[val.argmax()]
    ax[0].plot(best[1] + best[2] / 2, best[2] * np.sqrt(3) / 2, "*", color="white", mec="black", ms=12)
    for (a, b), name, ha in (((0, -0.03), "model 1", "center"), ((1, -0.03), "model 2", "center"), ((0.5, 0.89), "model 3", "center")):
        ax[0].text(a, b, name, ha=ha, va="top" if b < 0 else "bottom")
    ax[0].axis("off")
    ax[0].set_title("(a) Diversity over all weights; star: largest", y=1.12)
    fig.colorbar(c, ax=ax[0])
    a, b, t = np.array([0.9, 0.05, 0.05]), np.array([0.05, 0.15, 0.8]), np.linspace(0, 1, 101)
    mix = np.outer(1 - t, a) + np.outer(t, b)
    line, chord = (mix @ u * mix).sum(1), (1 - t) * quad(a, u) + t * quad(b, u)
    ax[1].plot(t, line, **LINES[0], label="Diversity of the mixture")
    ax[1].plot(t, chord, **LINES[1], label="Average of the two ends")
    ax[1].fill_between(t, chord, line, facecolor="0.92", hatch="///", edgecolor="0.6", lw=0, label="Gain, equal to the formula")
    ax[1].set(title="(b) Mixing two sets of weights", xlabel="Share of the second set", ylabel="Component diversity")
    ax[1].legend(loc="lower right")
    out.picture(fig, "theorem13_concavity")
    return dict(best_weights=best.tolist(), largest=float(val.max()))


def feedback(rng, out):
    """Theorem 14: simulated stability against the boundary."""
    a = 0.05
    c, beta = np.log((1 - a) / a), 0.5 - a
    grid = (np.arange(60) + 0.5) / 60
    settled = np.zeros((60, 60))
    for i, lam in enumerate(grid):
        for j, kappa in enumerate(grid):
            path = np.asarray(core.feedback_path(a, kappa, lam, 1e-3, 0.5, 6000))
            settled[i, j] = np.abs(path[-200:, 1]).max() < 5e-4  # log odds started at .001
    fig, ax = panels(2, (8.4, 3.5))
    ax[0].pcolormesh(grid, grid, 1 - settled, cmap="Greys", vmin=0, vmax=2.2, shading="nearest", rasterized=True)
    k = np.linspace(0.001, 1, 400)
    edge = k / (c * beta - 1 + k)
    ax[0].plot(k, edge, **LINES[0], lw=2)
    ax[0].set(title="(a) Two models", xlabel=r"Speed of forgetting, $\kappa$", ylabel=r"Speed at which use moves the data, $\lambda$",
              xlim=(0, 1), ylim=(0, 1))
    ax[0].legend(handles=[Patch(facecolor="white", edgecolor="black", label="Simulation settles"), Patch(facecolor="0.55", label="It does not"),
                          plt.Line2D([], [], **LINES[0], lw=2, label="Theorem 14")], loc="upper right", frameon=True, framealpha=1)
    kappa, lam, cc = rng.uniform(0.02, 1, 20000), rng.uniform(0.02, 1, 20000), rng.uniform(0.2, 4, 20000)
    s = rng.uniform(-1.5, 1.5, 20000) * (kappa + lam - kappa * lam) / (2 * cc * lam)
    jac = np.stack([np.stack([1 - kappa, 2 * cc], 1), np.stack([-lam * s, 1 - lam], 1)], 1)
    radius = np.abs(np.linalg.eigvals(jac)).max(1)
    pos = np.where(s > 0, s / ((kappa + lam - kappa * lam) / (2 * cc * lam)), s / (kappa / (2 * cc)))
    show = np.abs(pos) < 2
    ax[1].plot(pos[show][:6000], radius[show][:6000], ".", color=MID, ms=1.5)
    ax[1].axhline(1, **LINES[1])
    for v in (-1, 1):
        ax[1].axvline(v, **LINES[0])
    ax[1].set(title="(b) Any smooth response", xlabel="Strength of response / its limit in the paper", ylabel="Spectral radius",
              ylim=(0, 2))
    ax[1].text(-1.95, 0.08, "use confirms\nthe models", fontsize=8)
    ax[1].text(1.05, 0.08, "use weakens\nthe models", fontsize=8)
    out.picture(fig, "theorem14_feedback")
    predicted = (1 - grid[None]) * (1 - grid[:, None]) + c * beta * grid[:, None] < 1
    clear = np.abs((1 - grid[None]) * (1 - grid[:, None]) + c * beta * grid[:, None] - 1) > 0.02
    return dict(settings=int(clear.sum()), disagree=int((predicted != settled.astype(bool))[clear].sum()), general=20000,
                general_disagree=int(((np.abs(pos) < 1) != (radius < 1)).sum()))


def estimation(rng, out, runs=2000):
    """Estimation error of a categorical law, equation for the expected squared Hellinger distance."""
    n, rows = np.array([10, 20, 50, 100, 200, 500, 1000, 2000, 5000]), {}
    fig, ax = panels(1, (5, 3.4))
    for k, m in enumerate((4, 20, 66)):
        p = rng.dirichlet(np.ones(m))
        mean = [float((hell(p, rng.multinomial(x, p, runs) / x)[0] ** 2).mean()) for x in n]
        bound = np.minimum(1, (m - 1) / (2 * n))
        ax[0].loglog(n, mean, marker="os^"[k], ms=4, **LINES[1], label=f"Found, {m} outcomes")
        ax[0].loglog(n, bound, marker="os^"[k], ms=4, mfc="white", **LINES[0], label=f"Bound, {m} outcomes")
        rows[f"{m} outcomes"] = (np.array(mean) / bound).tolist()
    ax[0].set(xlabel="Observations", ylabel="Mean squared Hellinger error")
    ax[0].legend()
    out.picture(fig, "estimation_error")
    return rows


def risk(rng, out, runs=4000):
    """Theorem 16 and Propositions 15 and 17."""
    fig, ax = panels(3, (10.5, 3.4))
    e = np.linspace(0, 0.4, 200)
    s0, ratio = 0.05, []
    ax[0].plot(e, envelope(s0, e), **LINES[0], label="Sharp bound, Theorem 16", zorder=3)
    ax[0].plot(e, np.minimum(1, s0 + np.sqrt(2) * e), **LINES[1], label="Linear bound, Proposition 15")
    pts = []
    for _ in range(runs):
        base = np.r_[s0 * rng.dirichlet(np.ones(2)), (1 - s0) * rng.dirichlet(np.ones(4))]
        up = 10 ** rng.uniform(0, 1.4)
        p = base * np.r_[np.full(2, up), np.ones(4)] * np.exp(rng.normal(0, rng.uniform(0, 0.5), 6))
        p /= p.sum()
        x = hell(base, p)[0, 0]
        pts.append((x, p[:2].sum()))
        if p[:2].sum() > s0:
            ratio.append((p[:2].sum() / envelope(s0, x), p[:2].sum() / min(1, s0 + np.sqrt(2) * x)))
    pts = np.array(pts)
    ax[0].plot(pts[:, 0], pts[:, 1], ".", color=MID, ms=1.5, label="Random laws near the stress law")
    ax[0].set(title="(a) Event with stress probability .05", xlabel="Hellinger distance from the stress law", ylabel="Probability of the event",
              xlim=(0, 0.4), ylim=(0, 0.7))
    ax[0].legend()
    for k, s in enumerate((0.001, 0.01, 0.05, 0.2)):
        ax[1].semilogy(e, envelope(s, e) / s, **LINES[k], label=f"Stress probability {s:g}")
    ax[1].set(title="(b) How far the probability can rise", xlabel="Hellinger distance from the stress law", ylabel="Largest probability / stress probability",
              ylim=(0.9, 3000))
    ax[1].legend(loc="upper left")
    # Dictionaries that agree on the event and share part of the rest: any diversity, one and the same worst case.
    s, eps, k = 0.05, 0.15, 6
    dv, worst = [], []
    for share in np.linspace(0, 1, 21):
        q = np.zeros((k, k + 2))
        q[:, 0], q[:, 1], q[range(k), range(2, k + 2)] = s, (1 - s) * (1 - share), (1 - s) * share
        dv.append(core.component_diversity(core.hellinger(q, q), np.full(k, 1 / k)))
        top = float(envelope(s, eps))
        p = np.r_[q[0, :1] * top / s, q[0, 1:] * (1 - top) / (1 - s)]
        assert abs(hell(p, q[0])[0, 0] - eps) < 1e-9
        worst.append(p[0])
    ax[2].plot(dv, worst, "o", ms=4, **LINES[1], label="Worst case that is attained")
    ax[2].axhline(envelope(s, eps), color=BLACK, label="Sharp bound")
    ax[2].axhline(s, color=MID, ls=":", label="Stress probability")
    ax[2].set(title="(c) Diversity does not lower the worst case", xlabel="Component diversity", ylabel="Probability of the event", ylim=(0, 0.3))
    ax[2].legend(loc="lower right", bbox_to_anchor=(1, 0.25))
    out.picture(fig, "theorem16_risk")
    ratio = np.array(ratio)
    return dict(cases=runs, sharp=ratio[:, 0].tolist(), linear=ratio[:, 1].tolist(), broken=int((ratio > 1 + 1e-9).sum()),
                diversity_range=[min(dv), max(dv)], worst_case=float(envelope(s, eps)))


def pooling(rng, out, runs=4000):
    """Proposition 18: what averaging can gain."""
    spread, gain = [], []
    for _ in range(runs):
        k = int(rng.integers(2, 7))
        q, w = rng.dirichlet(np.full(4, 10 ** rng.uniform(-0.7, 1)), k), rng.dirichlet(np.ones(k))
        p = w @ q if rng.random() < 0.5 else rng.dirichlet(np.ones(4))
        d2 = core.hellinger(q, q) ** 2
        single, pool = hell(p, q)[0], hell(p, w @ q)[0, 0]
        a, t = q[:, :2].sum(1), p[:2].sum()
        spread.append((quad(w, d2), w @ (a - t) ** 2 - (w @ a - t) ** 2))
        gain.append((np.sqrt(quad(w, d2)), w @ single - pool, single.min() - pool))
    spread, gain = np.array(spread), np.array(gain)
    fig, ax = panels(2, (8, 3.4))
    ax[0].plot(spread[:, 0], spread[:, 1], ".", color=MID, ms=1.5, label="4,000 random cases")
    ax[0].plot([0, spread[:, 0].max()], [0, spread[:, 0].max()], **LINES[0], label="Bound, part 1")
    ax[0].set(title="(a) Squared error removed by averaging", xlabel="Mean squared Hellinger distance", ylabel="Gain for one event")
    ax[1].plot(gain[:, 0], gain[:, 1], ".", color=LIGHT, ms=2, label="Over a model drawn at random")
    ax[1].plot(gain[:, 0], gain[:, 2], "x", color=BLACK, ms=1.6, mew=0.4, label="Over the best model")
    ax[1].plot([0, gain[:, 0].max()], [0, gain[:, 0].max()], **LINES[0], label="Bound, part 2")
    ax[1].set(title="(b) Distance from the truth removed by averaging", xlabel="Root mean squared Hellinger distance", ylabel="Gain",
              ylim=(-0.7, None))
    for x in ax:
        x.legend(loc="best")
    out.picture(fig, "theorem18_pooling")
    ok = gain[:, 0] > 1e-3
    return dict(cases=runs, event=(spread[ok, 1] / spread[ok, 0]).tolist(), average=np.maximum(0, gain[ok, 1] / gain[ok, 0]).tolist(),
                best=np.maximum(0, gain[ok, 2] / gain[ok, 0]).tolist(), better_than_best=float((gain[:, 2] > 0).mean()),
                better_than_average=float((gain[:, 1] > 0).mean()),
                broken=int((gain[:, 1] > gain[:, 0] + 1e-9).sum() + (spread[:, 1] > spread[:, 0] + 1e-12).sum()))


def correlation(rng, out, runs=2000):
    """Proposition 19 on random correlation matrices."""
    rows = []
    for _ in range(runs):
        n = int(rng.integers(3, 15))
        load = np.sqrt(np.clip(rng.uniform(0, 1) + rng.uniform(-0.2, 0.2, n), 0.01, 0.99))
        rho = np.outer(load, load)
        np.fill_diagonal(rho, 1)
        edges = np.asarray(core.mst_edges(np.sqrt(np.maximum(0, 2 * (1 - rho)))))
        rows.append((1 - rho.min(), edges.mean()))
    z = np.array(rows)
    fig, ax = panels(1, (5, 3.4))
    s = np.linspace(0, 1, 200)
    ax[0].plot(z[:, 0], z[:, 1], ".", color=MID, ms=2, label="Random one-factor matrices")
    ax[0].plot(s, np.sqrt(2 * s), **LINES[0], label="Bound; exact if all correlations are equal")
    ax[0].set(xlabel="1 minus the smallest correlation", ylabel="Mean edge of the spanning tree")
    ax[0].legend()
    out.picture(fig, "theorem19_correlation")
    return dict(cases=runs, ratio=(z[:, 1] / np.sqrt(2 * z[:, 0])).tolist(), broken=int((z[:, 1] > np.sqrt(2 * z[:, 0]) + 1e-12).sum()))


def barrier(d, f, delta):
    """For each model with a finite bar: the model at which the bar ends. Built from paths, not from the C++ kernel."""
    k = len(f)
    level = np.where(d <= delta, np.maximum(f[:, None], f[None]), np.inf)
    np.fill_diagonal(level, f)
    for m in range(k):
        level = np.minimum(level, np.maximum(level[:, m, None], level[None, m]))
    out = {}
    for i in range(k):
        end = min((level[i, j] for j in range(k) if f[j] < f[i]), default=np.inf)
        if f[i] + 1e-9 < end < np.inf:
            out[i] = int(np.argmin(np.abs(f - end)))
    return out


def rate(p, v, m):
    """Derivative of the Hellinger distance from model m when the data law p moves at velocity v."""
    return -(v * np.sqrt(m / p)).sum(-1) / (4 * hell(p, m)[0, 0])


def contraction(rng, out, runs=3000, h=1e-5):
    """Proposition 7: the rate at which a bar grows is the rate of its death level minus the rate of its birth level."""
    q = np.array([[0.64, 0.35, 0.01], [0.49, 0.255, 0.255], [0.64, 0.01, 0.35]])
    d, ends = core.hellinger(q, q), np.array([[0.84, 0.095, 0.065], [0.999, 0.0005, 0.0005], [0.84, 0.065, 0.095]])
    law = lambda t: (1 - t) ** 2 * ends[0] + 2 * t * (1 - t) * ends[1] + t ** 2 * ends[2]
    speed = lambda t: 2 * (1 - t) * (ends[1] - ends[0]) + 2 * t * (ends[2] - ends[1])
    ts, rows = np.linspace(0, 1, 400), []
    for t in ts:
        f = hell(law(t), q)[0]
        bars = barrier(d, f, 0.4)
        if len(bars) == 1:
            (i, b), = bars.items()
            rows.append((t, f[i], f[b], rate(law(t), speed(t), q[i]), rate(law(t), speed(t), q[b]), i))
    z = np.array(rows)
    length, growth = z[:, 2] - z[:, 1], z[:, 4] - z[:, 3]
    pred, seen, skipped = [], [], 0
    while len(pred) < runs:
        k = int(rng.integers(4, 10))
        models, p, target = rng.dirichlet(np.ones(4) * 2, k), rng.dirichlet(np.ones(4) * 3), rng.dirichlet(np.ones(4) * 3)
        dist, v = core.hellinger(models, models), target - p
        delta = np.quantile(dist[np.triu_indices(k, 1)], 0.35)
        now = [hell(p + s * h * v, models)[0] for s in (-1, 0, 1)]
        holders = [barrier(dist, f, delta) for f in now]
        for i, b in holders[1].items():
            if not all(x.get(i) == b for x in holders):
                skipped += 1  # the bar changes its end point inside the step, which the proposition excludes
                continue
            sizes = []
            for f in (now[0], now[2]):  # lengths from the C++ kernel
                bars = np.asarray(core.h0_lower_star(dist, f, delta)[0]).reshape(-1, 2)
                x = bars[np.argmin(np.abs(bars[:, 0] - f[i]))]
                sizes.append(x[1] - x[0])
            pred.append(rate(p, v, models[b]) - rate(p, v, models[i]))
            seen.append((sizes[1] - sizes[0]) / (2 * h))
    pred, seen = np.array(pred), np.array(seen)
    fig, ax = panels(3, (10.5, 3.4))
    for left in (0, 1):
        part = z[:, 5] == (0 if left else 2)
        ax[0].fill_between(z[part, 0], z[part, 1], z[part, 2], facecolor="0.92" if left else "0.8", lw=0, hatch="" if left else "///",
                           edgecolor="0.6", label="Bar shrinks" if growth[part].mean() < 0 else "Bar grows")
    ax[0].plot(z[:, 0], z[:, 2], **LINES[0], label="Death level")
    ax[0].plot(z[:, 0], z[:, 1], **LINES[1], label="Birth level")
    ax[0].set(title="(a) One bar as the data law moves", xlabel="Time", ylabel="Hellinger distance from the data law")
    ax[0].set_ylim(0.28, None)
    ax[0].legend(fontsize=7, ncol=2, loc="lower center")
    cut = np.flatnonzero(np.diff(z[:, 5])) + 1
    for n, part in enumerate(np.split(np.arange(len(z)), cut)):
        ax[1].plot(z[part, 0], growth[part], **LINES[0], label="Formula" if n == 0 else None)
        ax[1].plot(z[part, 0][::9], np.gradient(length[part], z[part, 0])[::9], "o", ms=4, mfc="white", mec=BLACK,
                   label="Measured from the bar" if n == 0 else None)
    ax[1].axhline(0, color=MID, lw=0.7)
    ax[1].set(title="(b) Rate of change of its length", xlabel="Time", ylabel="Rate")
    ax[1].legend()
    lim = np.quantile(np.abs(pred), 0.995)
    ax[2].plot(pred, seen, ".", color=MID, ms=2, label=f"{len(pred):,} random bars")
    ax[2].plot([-lim, lim], [-lim, lim], **LINES[0], lw=0.8, label="Equal")
    ax[2].set(title="(c) Formula against measurement", xlabel="Death rate minus birth rate", ylabel="Measured rate", xlim=(-lim, lim), ylim=(-lim, lim))
    ax[2].legend()
    out.picture(fig, "theorem07_contraction", paper=True)
    clear = np.abs(pred) > 1e-6
    return dict(cases=len(pred), changed_end_point=skipped, largest_error=float(np.abs(pred - seen).max()),
                shrinking=int((pred < 0).sum()), wrong_sign=int((np.sign(pred) != np.sign(seen))[clear].sum()))


def tightness(out, rows):
    """All inequalities on one scale: 1 means that the bound is reached."""
    fig, ax = panels(1, (7.5, 4.6))
    names = list(rows)[::-1]
    ax[0].boxplot([rows[n] for n in names], vert=False, whis=(5, 95), showfliers=False, widths=0.55, patch_artist=True,
                  boxprops=dict(facecolor=LIGHT), medianprops=dict(color=BLACK))
    ax[0].plot([max(rows[n]) for n in names], range(1, len(names) + 1), "D", color=BLACK, ms=4, label="Largest value found")
    ax[0].axvline(1, color=BLACK, ls="--", lw=1)
    ax[0].set_yticks(range(1, len(names) + 1), names)
    ax[0].set(xlabel="Value found / bound (1 means that the bound is reached)", xlim=(0, 1.04))
    ax[0].legend(loc="upper center", bbox_to_anchor=(0.5, 1.1))
    out.picture(fig, "tightness", paper=True)


def run(out):
    make = lambda i: np.random.default_rng(SEED + i)
    r = dict(seed=SEED, theorem_1=selection(make(0), out), theorem_2=stability(make(1), out), identities=identities(make(2), out),
             theorem_11=direction(make(3), out), theorems_9_10_12=changes(make(4), out), theorem_13=concavity(out),
             theorem_14=feedback(make(5), out), estimation=estimation(make(6), out), theorem_16=risk(make(7), out),
             proposition_18=pooling(make(8), out), proposition_19=correlation(make(9), out), proposition_7=contraction(make(10), out))
    c, p = r["theorems_9_10_12"], r["proposition_18"]
    rows = {"Thm 2: diagram, Hellinger": r["theorem_2"].pop("ratio"), "Thm 2: Hellinger, KL": r["theorem_2"].pop("kl_ratio"),
            "Thm 9: models and weights move": c.pop("nine"), "Thm 10: largest value": c.pop("ten"),
            "Thm 12: models replaced": c.pop("twelve"), "Estimation error": sum(r["estimation"].values(), []),
            "Prop. 15: linear loss bound": r["theorem_16"].pop("linear"), "Thm 16: sharp loss bound": r["theorem_16"].pop("sharp"),
            "Prop. 18: one event": p.pop("event"), "Prop. 18: over a random model": p.pop("average"),
            "Prop. 18: over the best model": p.pop("best"), "Prop. 19: correlation": r["proposition_19"].pop("ratio")}
    tightness(out, rows)
    out.table("theorem_tightness", [dict(bound=k, cases=len(v), median=float(np.median(v)), high=float(np.quantile(v, 0.95)),
                                         largest=float(max(v))) for k, v in rows.items()])
    out.json("theorems", r)
