"""Small statistical helpers shared by the experiments."""
import numpy as np
from scipy.stats import rankdata


def kl(p, q):
    """Relative entropy of strictly positive finite laws, in nats, along the last axis."""
    return np.sum(p * (np.log(p) - np.log(q)), axis=-1)


def entropy(p):
    p = np.asarray(p)
    p = p[p > 0]
    return float(-np.sum(p * np.log(p)))


def auc(negative, positive):
    """Probability that a positive case outranks a negative one, ties counted as one half."""
    n, m = len(negative), len(positive)
    z = rankdata(np.r_[negative, positive])
    return float((z[n:].sum() - m * (m + 1) / 2) / (n * m))
