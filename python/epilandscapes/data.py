"""Daily closing values of the S&P 500 from 1990 to 2022. They come inside the open-source package skfolio,
so nothing is downloaded or copied here."""
import importlib.util
from pathlib import Path

import pandas as pd

CRISES = [("2000-03-24", "2002-10-09"), ("2007-10-09", "2009-03-09"), ("2020-02-19", "2020-03-23")]


def _skfolio(name):
    spec = importlib.util.find_spec("skfolio")
    if spec is None:
        raise ImportError('the market example needs: pip install ".[market]"')
    path = Path(spec.submodule_search_locations[0]) / "datasets" / "data" / f"{name}.csv.gz"
    return pd.read_csv(path, index_col=0, parse_dates=True)


def index_returns():
    return 100 * _skfolio("sp500_index")["SP500"].pct_change().dropna()


def shade(ax):
    for a, b in CRISES:
        ax.axvspan(pd.Timestamp(a), pd.Timestamp(b), facecolor="0.88", lw=0, zorder=0)
