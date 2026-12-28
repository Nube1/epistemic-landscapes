"""Persistent Homology of Epistemic Landscapes: the six synthetic experiments."""
import numpy as np
from scipy.spatial.distance import cdist
from scipy.special import expit, logsumexp
from scipy.stats import kurtosis

from . import _core as core
from .output import BLACK, DARK, LIGHT, MID, plt
from .stats import auc, entropy, kl

SEED, SEED_FEEDBACK = 20261226, 20261227
U = np.array([1, -1, 0]) / np.sqrt(2)
V = np.array([1, 1, -2]) / np.sqrt(6)


def pairwise(d, p):
    return float(p @ d @ p)


def truncated_bar_entropy(d):
    z = np.r_[core.mst_edges(d), 1.0]
    return entropy(z / z.sum())


def diversity_experiment(out):
    theta = np.linspace(0, 2 * np.pi, 12, endpoint=False)
    circle = np.outer(np.cos(theta), U) + np.outer(np.sin(theta), V)
    p = np.ones(12) / 12
    rows = []
    for r in np.linspace(0.001, 0.34, 30):
        q = np.ones((12, 3)) / 3 + r * circle
        d = core.hellinger(q, q)
        rows.append(dict(radius=float(r), shannon=entropy(p), integrated_cluster=core.component_diversity(d, p),
                         mean_hellinger=pairwise(d, p), truncated_entropy=truncated_bar_entropy(d)))
    out.table("diversity", rows)
    x = [z["radius"] for z in rows]
    fig, ax = plt.subplots(1, 2, figsize=(8, 3.2))
    ax[0].plot(x, [z["shannon"] for z in rows], color=BLACK)
    ax[0].set(xlabel="Dictionary radius", ylabel="Label entropy (nats)", ylim=(0, 2.8))
    ax[1].plot(x, [z["integrated_cluster"] for z in rows], color=BLACK, label="Component diversity")
    ax[1].plot(x, [z["mean_hellinger"] for z in rows], color=DARK, ls="--", label="Mean Hellinger distance")
    ax[1].plot(x, [z["truncated_entropy"] for z in rows], color=MID, ls=":", label="Truncated bar entropy")
    ax[1].set(xlabel="Dictionary radius", ylabel="Geometric summary")
    ax[1].legend()
    out.figure(fig, "diversity")
    return rows


def landscape_experiment(out):
    theta = np.linspace(-1.25, 1.25, 13)
    models = np.ones((13, 3)) / 3 + 0.30 * (np.outer(np.cos(theta), U) + np.outer(np.sin(theta), V))
    d = core.hellinger(models, models)
    near, second = np.diag(d, 1), np.diag(d, 2)
    delta = float((near.max() + second.min()) / 2)
    assert near.max() < delta < second.min()
    rows = []
    for s in np.linspace(0, 1, 101):
        law = (1 - s) * models[0] + s * models[-1]
        f = core.hellinger(law[None], models)[0]
        div = kl(law, models)
        bars, parts = core.h0_lower_star(d, f, delta)
        assert parts == 1
        back = max(s - 0.01, 0)
        prev = (1 - back) * models[0] + back * models[-1]
        rows.append(dict(t=float(s), birth_left=float(f[0]), birth_right=float(f[-1]), H_winner=int(f.argmin()),
                         KL_winner=int(div.argmin()), max_finite_H0=float(max(bars[:, 1] - bars[:, 0], default=0)),
                         KL_left_minus_right=float(div[0] - div[-1]),
                         one_step_Hellinger=float(core.hellinger(law[None], prev[None])[0, 0])))
    out.table("landscape", rows)
    x = [z["t"] for z in rows]
    fig, ax = plt.subplots(2, 1, figsize=(7, 5.3), sharex=True)
    ax[0].plot(x, [z["birth_left"] for z in rows], color=BLACK, label="Left endpoint")
    ax[0].plot(x, [z["birth_right"] for z in rows], color=DARK, ls="--", label="Right endpoint")
    ax[0].plot(x, [z["max_finite_H0"] for z in rows], color=BLACK, ls=":", label="Longest finite $H_0$ bar")
    ax[0].set(ylabel="Hellinger filtration scale")
    ax[0].legend()
    ax[1].step(x, [z["H_winner"] for z in rows], where="mid", color=BLACK, label="Hellinger winner")
    ax[1].step(x, [z["KL_winner"] for z in rows], where="mid", color=MID, ls="--", label="KL winner")
    ax[1].set(xlabel="Interpolation fraction", ylabel="Winning model index (0 to 12)")
    ax[1].legend()
    out.figure(fig, "landscape")
    return delta, rows


def returns_experiment(out, rng, n=50, replicates=100):
    rows = []
    for kind in ("Gaussian", "Rare jumps", "Oscillatory"):
        for rep in range(replicates):
            if kind == "Gaussian":
                x = rng.normal(size=n)
            elif kind == "Rare jumps":
                x = (rng.normal(size=n) + rng.choice([-1, 0, 1], size=n, p=[0.025, 0.95, 0.025]) * 6) / np.sqrt(2.8)
            else:
                x = (np.sqrt(2) * np.sin(2 * np.pi * np.arange(n) / 13 + rng.uniform(0, 2 * np.pi))
                     + 0.15 * rng.normal(size=n)) / np.sqrt(1 + 0.15 ** 2)
            cloud = np.column_stack([x[2:], x[1:-1], x[:-2]])
            rows.append(dict(regime=kind, replicate=rep, h1_landscape_L2=core.h1_landscape_norm(cdist(cloud, cloud)),
                             max_abs=float(np.max(np.abs(x))), excess_kurtosis=float(kurtosis(x, bias=False))))
    out.table("returns", rows)
    cols = ("h1_landscape_L2", "max_abs", "excess_kurtosis")
    arr = {k: np.array([[z[c] for c in cols] for z in rows if z["regime"] == k])
           for k in ("Gaussian", "Rare jumps", "Oscillatory")}
    fig, ax = plt.subplots(1, 2, figsize=(8, 3.6))
    for j, (title, label) in enumerate([("$H_1$ landscape norm", "Landscape norm"),
                                        ("Maximum absolute return", "Absolute return")]):
        box = ax[j].boxplot([a[:, j] for a in arr.values()], tick_labels=["Gaussian", "Rare\njumps", "Oscillatory"],
                            showfliers=False, medianprops=dict(color=BLACK, lw=1.8), patch_artist=True)
        for patch, face, hatch in zip(box["boxes"], ("white", LIGHT, "0.9"), ("", "///", "...")):
            patch.set(facecolor=face, hatch=hatch, edgecolor=BLACK)
        ax[j].set(ylabel=label, title=title)
    out.figure(fig, "returns")
    return arr


def correlation_experiment(out, rng, assets=20, periods=250):
    rows = []
    for r in np.linspace(0, 0.99, 20):
        obs = np.sqrt(r) * rng.normal(size=(periods, 1)) + np.sqrt(1 - r) * rng.normal(size=(periods, assets))
        d = np.sqrt(np.maximum(0, 2 * (1 - np.corrcoef(obs, rowvar=False))))
        rows.append(dict(rho=float(r), sample_mean_mst=float(core.mst_edges(d).mean()),
                         population_mean_mst=float(np.sqrt(2 * (1 - r)))))
    out.table("correlation", rows)
    fig, ax = plt.subplots(figsize=(5.5, 3.3))
    x = [z["rho"] for z in rows]
    ax.plot(x, [z["sample_mean_mst"] for z in rows], "o", ms=3.5, color=BLACK, label="Simulated sample")
    ax.plot(x, [z["population_mean_mst"] for z in rows], color=DARK, ls="--", label="Population")
    ax.set(xlabel="Common correlation", ylabel="Mean MST edge length")
    ax.legend()
    out.figure(fig, "correlation")
    return rows


def feedback_experiment(out, a=0.05):
    c, beta = np.log((1 - a) / a), 0.5 - a
    pair = np.array([[a, 1 - a], [1 - a, a]])
    dist = core.hellinger(pair, pair)[0, 1]
    summary = {}
    fig, axs = plt.subplots(2, 2, figsize=(8, 5.4), sharex=True)
    for col, (name, (k, lam)) in enumerate({"stable": (0.2, 0.2), "unstable": (0.02, 0.6)}.items()):
        jac = np.array([[1 - k, 2 * c], [-lam * beta / 2, 1 - lam]])
        radius = float(max(abs(np.linalg.eigvals(jac))))
        path = core.feedback_path(a, k, lam, 0.4, 0.52, 400)
        div = 2 * path[:, 3] * (1 - path[:, 3]) * dist
        out.table(f"feedback_{name}", [dict(epoch=int(z[0]), log_odds=float(z[1]), p=float(z[2]), w_plus=float(z[3]),
                                            diversity=float(v)) for z, v in zip(path, div)])
        axs[0, col].plot(path[:, 0], path[:, 2], color=BLACK, lw=1, label="Outcome probability $p$")
        axs[0, col].plot(path[:, 0], path[:, 3], color=MID, ls="--", lw=1, label="Deployment weight $w$")
        axs[0, col].set(title=f"{name.capitalize()}: spectral radius {radius:.3f}", ylabel="Probability", ylim=(0, 1))
        axs[1, col].plot(path[:, 0], div, color=BLACK, lw=1)
        axs[1, col].axhline(dist / 2, color=MID, ls=":", lw=1)
        axs[1, col].set(xlabel="Epoch", ylabel="Component diversity", ylim=(0, dist * 0.56),
                        xlim=(0, 100))
        summary[name] = dict(kappa=k, spectral_radius=radius, determinant=float(np.linalg.det(jac)),
                             hellinger=float(dist), equilibrium_diversity=float(dist / 2),
                             last_100_diversity_min=float(div[-100:].min()),
                             last_100_diversity_max=float(div[-100:].max()), **{"lambda": lam})
    axs[0, 0].legend(loc="upper right")
    out.figure(fig, "feedback")
    return summary


def posterior_experiment(out, rng, replicates=5000, p=0.65, star=3, alpha=0.05):
    models = np.array([0.35, 0.45, 0.55, 0.65, 0.75])
    laws = np.c_[models, 1 - models]
    u = core.minimax(core.hellinger(laws, laws))
    gaps = kl(np.array([p, 1 - p]), laws)
    g = float(np.min(np.delete(gaps - gaps[star], star)))
    bound = float(np.max(np.abs(np.log(laws[star] / laws))))
    k, rows = len(models), []
    for n in (25, 100, 500, 2000, 5000, 10000):
        s = rng.binomial(n, p, size=replicates)
        ll = s[:, None] * np.log(models) + (n - s[:, None]) * np.log1p(-models)
        w = np.exp(ll - logsumexp(ll, axis=1, keepdims=True))
        div = np.einsum("bi,ij,bj->b", w, u, w)
        lower = float(expit(n * g - bound * np.sqrt(2 * n * np.log((k - 1) / alpha)) - np.log(k - 1)))
        rows.append(dict(n=n, posterior_lower=lower, median_posterior=float(np.median(w[:, star])),
                         q05_posterior=float(np.quantile(w[:, star], 0.05)),
                         observed_coverage=float(np.mean(w[:, star] >= lower - 1e-12)),
                         diversity_upper=float(min(1, 2 * (1 - lower))), median_diversity=float(np.median(div)),
                         max_diversity=float(np.max(div))))
    out.table("posterior_concentration", rows)
    x = [z["n"] for z in rows]
    fig, ax = plt.subplots(1, 2, figsize=(8, 3.2))
    ax[0].semilogx(x, [z["posterior_lower"] for z in rows], "--", color=MID, label="95% guaranteed lower bound")
    ax[0].semilogx(x, [z["median_posterior"] for z in rows], "-o", ms=3, color=BLACK, label="Median")
    ax[0].semilogx(x, [z["q05_posterior"] for z in rows], ":", color=BLACK, label="5th percentile")
    ax[0].set(xlabel="Number of observations", ylabel="Posterior mass on true model", ylim=(-0.02, 1.02))
    ax[0].legend(loc=(0.27, 0.22))
    ax[1].loglog(x, [max(z["median_diversity"], 1e-100) for z in rows], "o-", ms=3, color=BLACK)
    ax[1].set(xlabel="Number of observations", ylabel="Median component diversity")
    out.figure(fig, "posterior_concentration")
    return dict(g=g, B=bound, replications=replicates, alpha=alpha, rows=rows)


def run(out):
    rng = np.random.default_rng(SEED)
    diversity = diversity_experiment(out)
    delta, land = landscape_experiment(out)
    arr = returns_experiment(out, rng)
    correlation_experiment(out, rng)
    # The feedback generator first draws the random dictionaries used by the theorem checks
    # in the original script. Repeating those draws keeps the archived posterior results exact.
    rng = np.random.default_rng(SEED_FEEDBACK)
    for _ in range(100):
        rng.dirichlet(np.ones(5), 8), rng.dirichlet(np.ones(5), 8)
        rng.dirichlet(np.ones(8)), rng.dirichlet(np.ones(8)), rng.uniform(size=2)
    summary = dict(
        seeds=[SEED, SEED_FEEDBACK], delta=delta, radius_endpoints=[diversity[0], diversity[-1]],
        max_bar=max(z["max_finite_H0"] for z in land), midpoint_bar=land[50]["max_finite_H0"],
        winner_disagreement_epochs=sum(z["H_winner"] != z["KL_winner"] for z in land),
        regimes={k: dict(median=np.median(x, axis=0).tolist(), iqr=np.quantile(x, [0.25, 0.75], axis=0).tolist())
                 for k, x in arr.items()},
        auc_jump_vs_gaussian=[auc(arr["Gaussian"][:, j], arr["Rare jumps"][:, j]) for j in range(3)],
        auc_osc_vs_gaussian=[auc(arr["Gaussian"][:, j], arr["Oscillatory"][:, j]) for j in range(3)],
        feedback=feedback_experiment(out), posterior=posterior_experiment(out, rng))
    out.json("summary", summary)
    return summary
