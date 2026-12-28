"""C++ kernels against independent Python implementations and hand-derived values."""
import numpy as np
import pytest
from scipy.spatial.distance import cdist

import epilandscapes
from epilandscapes import reference as ref

RNG = np.random.default_rng(20261228)


def dictionary(k=7, m=4):
    q = RNG.dirichlet(np.ones(m), k)
    return q, epilandscapes.hellinger(q, q)


def test_diversity_matches_ultrametric_form():
    for _ in range(100):
        _, d = dictionary()
        w = RNG.dirichlet(np.ones(7))
        assert epilandscapes.component_diversity(d, w) == pytest.approx(ref.component_diversity(d, w), abs=1e-12)
        np.testing.assert_allclose(epilandscapes.minimax(d), ref.minimax(d), atol=0)


def test_diversity_ignores_duplicated_models():
    q, d = dictionary(4)
    w = RNG.dirichlet(np.ones(4))
    q2, w2 = np.vstack([q, q[0]]), np.r_[w, w[0] / 3]
    w2[0] *= 2 / 3
    assert epilandscapes.component_diversity(epilandscapes.hellinger(q2, q2), w2) == pytest.approx(epilandscapes.component_diversity(d, w))


def test_diversity_stability_bound():
    for _ in range(100):
        q, d = dictionary()
        q2 = 0.99 * q + 0.01 * RNG.dirichlet(np.ones(4), 7)
        w = RNG.dirichlet(np.ones(7))
        w2 = 0.95 * w + 0.05 * RNG.dirichlet(np.ones(7))
        eta, tv = np.diag(epilandscapes.hellinger(q, q2)).max(), np.abs(w - w2).sum() / 2
        gap = abs(epilandscapes.component_diversity(d, w) - epilandscapes.component_diversity(epilandscapes.hellinger(q2, q2), w2))
        assert gap <= 2 * eta + 2 * tv + 1e-12


def test_persistence_matches_reference():
    for _ in range(20):
        x = RNG.normal(size=(14, 3))
        d = cdist(x, x)
        np.testing.assert_allclose(np.sort(epilandscapes.h1_rips(d), axis=0), np.sort(ref.h1_rips(d), axis=0), atol=1e-12)
        f = RNG.uniform(size=14)
        a, n = epilandscapes.h0_lower_star(d, f, 1.2)
        b, m = ref.h0_lower_star(d, f, 1.2)
        np.testing.assert_allclose(a, b, atol=0)
        assert n == m


def test_no_loops_among_scalar_scores():
    for _ in range(50):
        s = RNG.normal(size=20)
        assert len(epilandscapes.h1_rips(np.abs(s[:, None] - s))) == 0


def test_bad_input_is_refused():
    with pytest.raises(ValueError):
        epilandscapes.mst_edges(np.zeros((2, 3)))
    with pytest.raises(ValueError):
        epilandscapes.component_diversity(np.zeros((3, 3)), [0.5, 0.5])
