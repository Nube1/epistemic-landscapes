"""Daily prices for the study of many markets. Each file is downloaded once from a fixed version of a public
repository and kept in data/, which git ignores. No price is stored in this repository."""
import urllib.request
import warnings
from pathlib import Path

import numpy as np
import pandas as pd

from .data import index_returns

RAW = "https://raw.githubusercontent.com"
QRM = f"{RAW}/cran/qrmdata/fdf2539473e37d9624e7dbca93f006b762d87eef/data"
FED = f"{RAW}/datasets/exchange-rates/d0c1bf78d42daab9d5c57891272efd4489d6827c/data/daily.csv"
OIL = f"{RAW}/datasets/oil-prices/f2bffc92469d58597d379c605a11090e528c3afb/data/brent-daily.csv"
GAS = f"{RAW}/datasets/natural-gas/488f5283ecac60f4faa73f7907a6d88805868864/data/daily.csv"

EQUITY = {"S&P 500": "SP500", "Dow Jones": "DJ", "NASDAQ 100": "NASDAQ", "FTSE 100": "FTSE", "DAX": "DAX", "CAC 40": "CAC",
          "Swiss Market Index": "SMI", "Euro Stoxx 50": "EURSTOXX", "Nikkei 225": "NIKKEI", "Hang Seng": "HSI",
          "Shanghai Composite": "SSEC", "CSI 300": "CSI"}
CURRENCY = {"Australian dollar": "Australia", "Brazilian real": "Brazil", "Canadian dollar": "Canada", "Chinese yuan": "China",
            "Danish krone": "Denmark", "Euro": "Euro", "Hong Kong dollar": "Hong Kong", "Indian rupee": "India",
            "Japanese yen": "Japan", "Malaysian ringgit": "Malaysia", "Mexican peso": "Mexico",
            "New Zealand dollar": "New Zealand", "Norwegian krone": "Norway", "Singapore dollar": "Singapore",
            "South African rand": "South Africa", "South Korean won": "South Korea", "Swedish krona": "Sweden",
            "Swiss franc": "Switzerland", "Taiwan dollar": "Taiwan", "Thai baht": "Thailand", "Pound sterling": "United Kingdom",
            "Venezuelan bolivar": "Venezuela"}
COMMODITY = {"Brent crude oil": OIL, "Natural gas": GAS, "Gold": "GOLD"}


def _file(url, folder):
    parts = url.split("/")
    path = Path(folder) / f"{parts[4]}-{parts[5][:7]}-{parts[-1]}"
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        urllib.request.urlretrieve(url, path)
    return path


def _xts(path):
    """The single price series in an R data file from the package qrmdata."""
    import rdata

    with warnings.catch_warnings():
        warnings.simplefilter("ignore")
        node = rdata.parser.parse_file(path).object.value[0]
    item, index = node.attributes, None
    while item is not None and item.info.type.name == "LIST":
        tag = item.tag.referenced_object or item.tag
        if tag.value.value == b"index":
            index = np.asarray(item.value[0].value, float)
        item = item.value[1]
    values = np.asarray(node.value, float)
    return pd.Series(values[:len(index)], pd.to_datetime(index, unit="s").normalize()).dropna()


def returns(folder):
    """Percentage changes by market and class. A currency is priced in US dollars, so a fall is a loss against the dollar."""
    out = {}
    for name, code in EQUITY.items():
        r = 100 * _xts(_file(f"{QRM}/{code}.rda", folder)).pct_change().dropna()
        if name == "S&P 500":  # the paper's series takes over where this one ends
            later = index_returns()
            r = pd.concat([r, later[later.index > r.index[-1]]])
        out[name] = ("Equity index", r)
    fed = pd.read_csv(_file(FED, folder), parse_dates=["Date"]).pivot(index="Date", columns="Country", values="Exchange rate")
    for name, country in CURRENCY.items():
        out[name] = ("Currency", 100 * (1 / fed[country].dropna()).pct_change().dropna())
    for name, where in COMMODITY.items():
        p = (_xts(_file(f"{QRM}/{where}.rda", folder)) if where == "GOLD" else
             pd.read_csv(_file(where, folder), index_col=0, parse_dates=True)["Price"].dropna())
        out[name] = ("Commodity", 100 * p.pct_change().dropna())
    return out
