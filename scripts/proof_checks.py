"""Numerical checks of the identities, bounds and counterexamples in the landscapes supplement.
They are not proofs; the proofs are in paper/supplement.tex. Writes results/proof_checks.json."""
import json
from pathlib import Path

import numpy as np

import epilandscapes
from epilandscapes import reference as ref
from epilandscapes.stats import kl

OUT = Path(__file__).resolve().parents[1] / "results/proof_checks.json"


def partitions(d):
    """Each interval of scale on which the components do not change, with the components."""
    u = ref.minimax(d)
    cuts = np.unique(np.r_[0.0, u.ravel(), 1.0])
    for low, high in zip(cuts[:-1], cuts[1:]):
        rest, groups = set(range(len(d))), []
        while rest:
            group = set(np.flatnonzero(u[min(rest)] <= low + 1e-14).tolist())
            groups.append(sorted(group))
            rest -= group
        yield high - low, groups


def random_checks(rng, repeats=100):
    names = ("merge_identity", "component_integral", "concavity_identity", "correspondence_bound_violation",
             "sharp_event_excess")
    worst = dict.fromkeys(names, 0.0)
    for _ in range(repeats):
        q = rng.dirichlet(np.ones(4), 6)
        d = epilandscapes.hellinger(q, q)
        a, b, theta = rng.dirichlet(np.ones(6)), rng.dirichlet(np.ones(6)), rng.uniform()
        div = lambda w: ref.component_diversity(d, w)
        parts = list(partitions(d))
        integral = sum(width * (1 - sum(a[g].sum() ** 2 for g in groups)) for width, groups in parts)
        gap = div(theta * a + (1 - theta) * b) - theta * div(a) - (1 - theta) * div(b)
        formula = theta * (1 - theta) * sum(width * sum((a[g].sum() - b[g].sum()) ** 2 for g in groups)
                                            for width, groups in parts)
        # Replace every model by two nearby laws that share its weight.
        old = np.repeat(np.arange(6), 2)
        q2 = 0.98 * q[old] + 0.02 * rng.dirichlet(np.ones(4), 12)
        d2, w2 = epilandscapes.hellinger(q2, q2), (a[:, None] * rng.dirichlet(np.ones(2), 6)).ravel()
        distortion = np.abs(d[np.ix_(old, old)] - d2).max()
        s, eps = rng.uniform(size=2)
        top = np.sin(min(np.pi / 2, np.arcsin(np.sqrt(s)) + np.arccos(1 - eps ** 2))) ** 2
        reached = epilandscapes.hellinger(np.array([[s, 1 - s]]), np.array([[top, 1 - top]]))[0, 0]
        values = (abs(epilandscapes.component_diversity(d, a) - div(a)), abs(integral - div(a)), abs(gap - formula),
                  max(0.0, abs(div(a) - ref.component_diversity(d2, w2)) - distortion), max(0.0, reached - eps))
        for name, value in zip(names, values):
            worst[name] = max(worst[name], float(value))
    return worst


def counterexamples():
    p, q = np.array([0.9, 0.1]), np.array([[0.7, 0.3], [0.99, 0.01]])
    m = np.array([[0.64, 0.35, 0.01], [0.49, 0.255, 0.255], [0.64, 0.01, 0.35]])
    d, out = epilandscapes.hellinger(m, m), {}
    for name, law in (("initial", m[0]), ("final", np.array([0.98, 0.011, 0.009]))):
        divergence = kl(law, m)
        out[f"kl_advantage_{name}"] = float(divergence[2] - divergence[0])
        out[f"finite_bars_{name}"] = ref.h0_lower_star(d, epilandscapes.hellinger(law[None], m)[0], 0.4)[0].tolist()
    return {"ranking": {"kl": kl(p, q).tolist(), "hellinger": epilandscapes.hellinger(p[None], q)[0].tolist()},
            "declining_advantage": out}


def loop_example():
    """Four models in a ring: the adequacy filtration has a loop, and the similarity filtration one finite bar."""
    a, b = np.array([0.3, 0.7]), np.array([0.7, 0.3])
    m = np.stack([np.outer(x, y).ravel() for x, y in ((a, a), (a, b), (b, b), (b, a))])
    d = epilandscapes.hellinger(m, m)
    edges = int((d[np.triu_indices(4, 1)] <= 0.35).sum())
    return dict(birth=float(epilandscapes.hellinger(np.full((1, 4), 0.25), m).max()), edges_at_035=edges,
                similarity_bar=epilandscapes.h1_rips(d).tolist())


def jacobian_error():
    worst, a = 0.0, 0.05
    c, beta, step = np.log((1 - a) / a), 0.5 - a, np.eye(2) * 1e-6
    for kappa, lam in ((0.2, 0.2), (0.02, 0.6)):
        f = lambda z: np.array([(1 - kappa) * z[0] + c * (2 * z[1] - 1),
                                (1 - lam) * z[1] + lam * (0.5 - beta * np.tanh(z[0] / 2))])
        z = np.array([0.0, 0.5])
        numeric = np.column_stack([(f(z + e) - f(z - e)) / 2e-6 for e in step])
        exact = np.array([[1 - kappa, 2 * c], [-lam * beta / 2, 1 - lam]])
        worst = max(worst, float(np.abs(numeric - exact).max()))
    return worst


def selection_checks(rng, repeats=2000):
    """Covariance identity, and the weight above which gains by the leader always lower diversity."""
    x, g = np.polynomial.legendre.leggauss(60)
    x, g, identity, rise, shift = (x + 1) / 2, g / 2, 0.0, 0.0, 0.0
    tilt = lambda p, z, s: (lambda w: w / w.sum())(p * np.exp(s * (z - z.max())))
    for _ in range(repeats):
        k = int(rng.integers(2, 7))
        q = rng.dirichlet(np.ones(4), k)
        u = ref.minimax(epilandscapes.hellinger(q, q))
        div = lambda w: w @ u @ w
        p, z = rng.dirichlet(np.ones(k)), rng.normal(size=k)
        total = 0.0
        for s, weight in zip(x, g):
            w = tilt(p, z, s)
            v = u @ w
            total += 2 * weight * (w @ (z * v) - (w @ z) * (w @ v))
        identity = max(identity, abs(total - div(tilt(p, z, 1)) + div(p)))
        p2 = rng.dirichlet(np.ones(k))
        if (p2 - p) @ u @ p <= 0:
            shift = max(shift, div(p2) - div(p))
        ratio = u[0, 1:].max() / u[0, 1:].min()
        lead = rng.uniform(ratio / (1 + ratio), 1)
        p = np.r_[lead, (1 - lead) * rng.dirichlet(np.ones(k - 1))]
        z = np.r_[0, -rng.exponential(size=k - 1)]
        rise = max(rise, div(tilt(p, z, 1)) - div(p))
    return dict(covariance_identity=float(identity), rise_above_threshold=float(max(0, rise)),
                rise_without_shift=float(shift))


def other_checks(rng, repeats=2000):
    out = dict(pooling_bound=0.0, long_bar_loss=0.0, agreeing_models=0.0, feedback_boundary=0.0)
    for _ in range(repeats):
        q, p, w = rng.dirichlet(np.ones(4) / 2, 5), rng.dirichlet(np.ones(4)), rng.dirichlet(np.ones(5))
        d, a, t = epilandscapes.hellinger(q, q), q[:, :2].sum(1), p[:2].sum()
        out["pooling_bound"] = max(out["pooling_bound"], w @ (a - t) ** 2 - (w @ a - t) ** 2 - w @ d ** 2 @ w)
        q, p = rng.dirichlet(np.ones(3), 7), rng.dirichlet(np.ones(3))
        r = 0.9 * p + 0.1 * rng.dirichlet(np.ones(3))
        d, eps = epilandscapes.hellinger(q, q), epilandscapes.hellinger(p[None], r[None])[0, 0]
        delta = np.quantile(d, 0.35)
        before, after = (np.sort(np.diff(ref.h0_lower_star(d, epilandscapes.hellinger(law[None], q)[0], delta)[0]).ravel())[::-1]
                         for law in (p, r))
        for i, length in enumerate(before):
            if length > 2 * eps + 1e-9:
                out["long_bar_loss"] = max(out["long_bar_loss"], length - 2 * eps - (after[i] if i < len(after) else 0))
        k = int(rng.integers(2, 7))
        q, w = rng.dirichlet(np.full(4, 0.5), k), rng.dirichlet(np.ones(k))
        truth = w @ q if rng.random() < 0.5 else rng.dirichlet(np.ones(4))
        single = epilandscapes.hellinger(truth[None], q)[0]
        pooled = epilandscapes.hellinger(truth[None], (w @ q)[None])[0, 0]
        limit = np.sqrt(w @ epilandscapes.hellinger(q, q) ** 2 @ w)
        out["pooling_gain"] = max(out.get("pooling_gain", 0.0), w @ single - pooled - limit)
        s, k = rng.uniform(0.01, 0.9), int(rng.integers(2, 9))
        q = np.zeros((k, k + 1))
        q[:, 0], q[range(k), range(1, k + 1)] = s, 1 - s
        value = ref.component_diversity(epilandscapes.hellinger(q, q), np.ones(k) / k)
        out["agreeing_models"] = max(out["agreeing_models"], abs(value - (1 - 1 / k) * np.sqrt(1 - s)))
        kappa, lam, c, slope = *rng.uniform(0.01, 1, 2), rng.uniform(0.1, 4), rng.uniform(-2, 2)
        stable = max(abs(np.linalg.eigvals([[1 - kappa, 2 * c], [-lam * slope, 1 - lam]]))) < 1
        inside = -kappa / (2 * c) < slope < (kappa + lam - kappa * lam) / (2 * c * lam)
        out["feedback_boundary"] += float(stable != inside)
    return {k: float(max(0, v)) for k, v in out.items()}


def run(seed=20261228):
    return {"seed": seed, "random_dictionaries": 100, "largest_discrepancy": random_checks(np.random.default_rng(seed)),
            "selection": selection_checks(np.random.default_rng(seed + 1)), "further": other_checks(np.random.default_rng(seed + 2)),
            "jacobian_error": jacobian_error(), "loop_example": loop_example(), **counterexamples()}


if __name__ == "__main__":
    OUT.write_text(json.dumps(run(), indent=2) + "\n")
    print(OUT.read_text())
