"""The experiments must reproduce the numbers in the archives they were ported from, and the
numbers printed in the paper must match results/."""
import json
import re
from pathlib import Path

import numpy as np
import pytest

ROOT = Path(__file__).resolve().parents[1]
load = lambda p: json.loads((ROOT / p).read_text())


def close(a, b):
    np.testing.assert_allclose(np.array(a, float), np.array(b, float), rtol=1e-9, atol=1e-12)


def test_landscapes_reproduce_archive():
    new, old, extra = (load(p) for p in ("results/summary.json", "tests/baseline/landscapes.json",
                                         "tests/baseline/landscapes_additional.json"))
    close(list(new["radius_endpoints"][0].values()), old["radius_endpoints"][0])
    close(list(new["radius_endpoints"][1].values()), old["radius_endpoints"][1])
    close([new["delta"], new["max_bar"], new["winner_disagreement_epochs"]],
          [old["delta"], old["max_bar"], old["winner_disagreement_epochs"]])
    for k, v in old["regimes"].items():
        close(new["regimes"][k]["median"], v["median"])
        close(new["regimes"][k]["iqr"], v["iqr"])
    close(new["auc_jump_vs_gaussian"], old["auc_jump_vs_gaussian"])
    for name, v in extra["feedback"].items():
        for k in ("spectral_radius", "last_100_diversity_min", "last_100_diversity_max"):
            assert new["feedback"][name][k] == pytest.approx(v[k], rel=1e-8)
    for a, b in zip(new["posterior"]["rows"], extra["posterior"]["rows"]):
        close(list(a.values())[:4], b[:4])


def test_every_figure_and_table_is_cited():
    for tex in (ROOT / "paper").glob("*.tex"):
        s = tex.read_text()
        for label in re.findall(r"\\label\{((?:fig|tab):[^}]+)\}", s):
            assert re.search(r"\\ref\{" + re.escape(label) + r"\}", s), f"{tex.name}: {label} is never cited"
        floats = len(re.findall(r"\\begin\{(?:figure|table)\}", s))
        assert floats == len(set(re.findall(r"\\label\{((?:fig|tab):[^}]+)\}", s))), tex
        for fig in re.findall(r"\\includegraphics[^{]*\{([^}]+)\}", s):
            assert (tex.parent / fig).exists(), f"{tex.name}: {fig} is missing"


def test_market_forecasts_use_the_past_only():
    """Changing returns from some day on must leave every earlier forecast as it was."""
    pytest.importorskip("skfolio")
    from epilandscapes import data, market_models as mm

    r = data.index_returns().iloc[:1700]
    s = r.copy()
    s.iloc[1500:] *= -3
    for f in (lambda x: mm.ewma_sd(x.to_numpy()), lambda x: mm.rolling_sd(x.to_numpy(), 250),
              lambda x: mm.garch(x, 1, "t")[1]):
        a, b = f(r), f(s)
        np.testing.assert_allclose(a[mm.START:1501], b[mm.START:1501], rtol=1e-10)
        assert not np.allclose(a[1510:], b[1510:])
