"""The further analyses in analysis/: no bound is broken, and the page says what the results say."""
import json
import re
import sys
from pathlib import Path

import numpy as np
import pandas as pd

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
load = lambda n: json.loads((ROOT / "results" / f"{n}.json").read_text())
page = lambda: re.sub(r"\s+", " ", (ROOT / "analysis/README.md").read_text(encoding="utf-8"))


def test_no_bound_is_broken():
    r = load("theorems")
    assert all(v["broken"] == 0 for v in r.values() if isinstance(v, dict) and "broken" in v)
    assert max(v["largest"] for v in r["identities"].values()) < 1e-14
    assert r["theorem_11"]["rises_above_threshold"] == 0
    assert r["theorem_14"]["disagree"] == r["theorem_14"]["general_disagree"] == 0
    assert r["proposition_7"]["wrong_sign"] == 0 and r["proposition_7"]["largest_error"] < 1e-8
    assert all(r["theorem_1"][k]["share_below_bound"] <= 0.05 for k in ("constant gap", "random gap"))
    assert (pd.read_csv(ROOT / "results/theorem_tightness.csv").largest <= 1 + 1e-9).all()


def test_bottleneck_distance():
    from epilandscapes.theorems import bottleneck
    e = np.array([0.0])
    bar = lambda *b: (np.array(b, float).reshape(-1, 2), e)
    assert bottleneck(bar((1, 3)), bar((1.2, 3.5))) == 0.5
    assert bottleneck(bar((1, 3)), bar()) == 1
    assert abs(bottleneck(bar((0, 4), (1, 1.2)), bar((0.3, 4))) - 0.3) < 1e-12


def test_lean_files_match_the_map():
    import proof_map
    saved, items = load("proof_map"), proof_map.lean()
    count = sum(v["kind"] in ("theorem", "lemma") for v in items.values())
    assert count == saved["lean"]["theorems"] == (ROOT / "lean/Axioms.lean").read_text().count("#print axioms")
    assert len(saved["results"]) == 19 and not any(r["missing"] for r in saved["results"])
    assert f"{count} theorems and {len(items) - count} definitions" in page()


def test_market_rules_and_page():
    from epilandscapes import markets
    s, t, r = pd.read_csv(ROOT / "results/markets_screen.csv"), pd.read_csv(ROOT / "results/markets.csv"), load("markets_summary")
    assert set(s[s.passes].market) == set(t.market) and len(t) == 25
    assert s[s.detail].kind.value_counts().to_dict() == markets.TAKE
    assert (t.equal_gap > 0).sum() == r["equal_higher_in_stress"] == 25 and r["equal_higher_clear"] == 22
    assert (t.diversity_gap < 0).sum() == r["diversity_lower_in_stress"] == 23 and r["diversity_lower_clear"] == 9
    assert r["falls_after_low"] == 0 and r["falls_after_high"] == 2 and r["falls_after_high_equal"] == 1
    assert f"{r['forecasts']:,} days" in page() and f"{r['fits_at_limit']} of the {r['fits']:,}" in page()
    p = pd.read_csv(ROOT / "results/markets_peaks.csv")
    assert p[p.month.between("2008-09", "2009-03")].market.nunique() == 20
    weights = t.set_index("market").filter(like="weight:")
    assert (weights.loc[s[s.passes & (s.kind == "Equity index")].market].idxmax(axis=1) == "weight: Asymmetric GARCH").all()


def test_falls_and_floating():
    from epilandscapes.markets import falls, floating
    x = lambda p: pd.Series(100 * np.diff(p) / np.array(p[:-1], float))
    assert falls(x([100, 79, 78, 90, 70, 100, 79])) == 2  # 78 to 90 is less than 20%, so one fall; then a second
    r = pd.Series(np.r_[np.zeros(100), np.ones(2000)])
    assert len(floating(r)) == 2000 + 49


def test_every_graph_is_on_the_page():
    shown = set(re.findall(r"\(figures/([\w.]+)\)", page()))
    assert shown == {f.name for f in (ROOT / "analysis/figures").glob("*.png")}


def test_table_by_type_of_market():
    s = pd.read_csv(ROOT / "results/markets_screen.csv").set_index("market")
    t = pd.read_csv(ROOT / "results/markets.csv").set_index("market").join(s[["kind", "forecasts"]])
    tex, short = (ROOT / "paper/main.tex").read_text(encoding="utf-8"), lambda v: f"{v:.3f}".lstrip("0")
    for kind, name in (("Equity index", "Equity indices"), ("Currency", "Currencies"), ("Commodity", "Crude oil")):
        g = t[t.kind == kind]
        cells = [short(g[c].mean()) for c in ("equal_stress", "equal_other", "diversity_stress", "diversity_other")]
        assert " & ".join([name, str(len(g)), f"{g.forecasts.sum():,}", *cells]) in tex
