"""Plain Python versions of the C++ kernels, kept as an independent check. They follow the
scripts that produced the archived results and are slow by design."""
import itertools

import numpy as np


def minimax(d):
    u = d.copy()
    for k in range(len(u)):
        u = np.minimum(u, np.maximum(u[:, k, None], u[None, k, :]))
    return u


def component_diversity(d, w):
    """The ultrametric form; the C++ version uses the merge identity instead."""
    return float(w @ minimax(d) @ w)


def _find(parent, i):
    while parent[i] != i:
        parent[i] = parent[parent[i]]
        i = parent[i]
    return i


def h0_lower_star(d, f, delta):
    n, parent, bars = len(f), list(range(len(f))), []
    for level, i, j in sorted((max(f[i], f[j]), i, j) for i in range(n) for j in range(i) if d[i, j] <= delta):
        a, b = _find(parent, i), _find(parent, j)
        if a == b:
            continue
        if (f[a], a) > (f[b], b):
            a, b = b, a
        if level > f[b] + 1e-12:
            bars.append((f[b], level))
        parent[b] = a
    return np.array(bars).reshape(-1, 2), len({_find(parent, i) for i in range(n)})


def h1_rips(d):
    n = len(d)
    edges = sorted((d[i, j], i, j) for i in range(n) for j in range(i))
    index = {(i, j): k for k, (_, i, j) in enumerate(edges)}
    triangles = sorted((max(t), *t) for t in ((index[j, i], index[k, i], index[k, j])
                                              for i, j, k in itertools.combinations(range(n), 3)))
    reduced, bars = {}, []
    for last, a, b, c in triangles:
        v = (1 << a) ^ (1 << b) ^ (1 << c)
        while v:
            pivot = v.bit_length() - 1
            if pivot not in reduced:
                reduced[pivot] = v
                if edges[last][0] - edges[pivot][0] > 1e-12:
                    bars.append((edges[pivot][0], edges[last][0]))
                break
            v ^= reduced[pivot]
    return np.array(bars).reshape(-1, 2)
