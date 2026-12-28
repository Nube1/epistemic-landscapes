"""One-day-ahead forecasts for index returns. A forecast for day t uses returns up to day t-1 only.
GARCH parameters are refitted at the start of each year on all earlier data."""
import numpy as np
from scipy.stats import norm, t as student

START = 1000  # days kept back before the first forecast


def ewma_sd(r, decay=0.94):
    v = np.empty(len(r))
    v[0] = np.var(r[:50])
    for i in range(1, len(r)):
        v[i] = decay * v[i - 1] + (1 - decay) * r[i - 1] ** 2
    return np.sqrt(v)


def rolling_sd(r, window):
    c = np.concatenate([[0], np.cumsum(r ** 2)])
    out = np.full(len(r), np.nan)
    out[window:] = np.sqrt((c[window:-1] - c[:-window - 1]) / window)
    return out


def garch(series, o, dist):
    """Mean, scale and degrees of freedom for each day, refitted yearly."""
    from arch import arch_model

    r, years = series.to_numpy(), series.index.year.to_numpy()
    mean, sd, nu = (np.full(len(r), np.nan) for _ in range(3))
    for year in np.unique(years[START:]):
        idx = np.nonzero(years == year)[0]
        first = max(idx[0], START)
        fit = arch_model(r[:first], p=1, o=o, q=1, dist=dist).fit(disp="off").params
        omega, alpha, beta, gamma = fit["omega"], fit["alpha[1]"], fit["beta[1]"], fit.get("gamma[1]", 0.0)
        e = r[:idx[-1] + 1] - fit["mu"]
        h = np.empty(len(e))
        h[0] = np.var(r[:first])
        for i in range(1, len(e)):
            h[i] = omega + (alpha + gamma * (e[i - 1] < 0)) * e[i - 1] ** 2 + beta * h[i - 1]
        use = slice(first, idx[-1] + 1)
        mean[use], sd[use] = fit["mu"], np.sqrt(h[use])
        nu[use] = fit.get("nu", np.nan)
    return mean, sd, nu


def cdf(x, mean, sd, nu=None):
    """Cumulative probability under a Gaussian law, or a Student-t law scaled to standard deviation sd."""
    if nu is None:
        return norm.cdf((x - mean) / sd)
    return student.cdf((x - mean) / (sd * np.sqrt((nu - 2) / nu)), nu)
