"""Checks of the identities, bounds and counterexamples stated in the landscapes supplement."""
import json
import re
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import proof_checks


def test_identities_bounds_and_counterexamples():
    r = proof_checks.run()
    assert max(r["largest_discrepancy"].values()) < 1e-12
    assert r["jacobian_error"] < 1e-8
    kl, hellinger = r["ranking"]["kl"], r["ranking"]["hellinger"]
    assert kl[0] < kl[1] and hellinger[0] > hellinger[1]
    c = r["declining_advantage"]
    assert 0 < c["kl_advantage_final"] < c["kl_advantage_initial"]
    assert c["finite_bars_initial"] == [] and len(c["finite_bars_final"]) == 1
    birth, death = c["finite_bars_final"][0]
    assert death - birth == pytest.approx(0.0779877, abs=1e-6)


def test_saved_checks_hold():
    r = json.loads((ROOT / "results/proof_checks.json").read_text())
    assert max(r["largest_discrepancy"].values()) < 1e-12 and r["jacobian_error"] < 1e-8


def test_every_landscapes_reference_is_cited():
    for name in ("main", "supplement"):
        s = (ROOT / f"paper/{name}.tex").read_text(encoding="utf-8")
        listed = re.findall(r"\\bibitem\[.*?\]\{(\w+)\}", s)
        cited = {k.strip() for m in re.findall(r"\\cite[tp]?\{([^}]+)\}", s) for k in m.split(",")}
        assert len(listed) == len(set(listed)) and set(listed) == cited, name


def test_later_theorems_hold():
    r = proof_checks.run()
    assert max(r["selection"].values()) < 1e-12 and max(r["further"].values()) < 1e-9


def test_market_and_comparison_numbers_in_the_paper():
    s = (ROOT / "paper/main.tex").read_text(encoding="utf-8")
    r = json.loads((ROOT / "results/studies.json").read_text())
    short = lambda v: f"{v:.3f}".lstrip("0")
    for name, p in r["market"]["periods"].items():
        row = (f"{name} & {short(p['diversity'])} [{short(p['interval'][0])}, {short(p['interval'][1])}] & "
               f"{short(p['pair'])} & {short(p['equal'])} & {p['leader']:.2f}".replace("0.", "."))
        assert row in s, row
    power = {(z["dictionary"], z["observations"], z["measure"]): z["power"] for z in r["comparison"]}
    group, chain, own, pair = "Separate groups", "Chain of models", "Component diversity", "Mean pairwise distance"
    for key, value in {(group, 50, own): 0.76, (group, 100, own): 0.99, (chain, 100, own): 0.58, (chain, 1000, own): 0.86,
                       (group, 50, pair): 0.94}.items():
        assert power[key] == pytest.approx(value, abs=0.0051) and f"{round(100 * value)}\\%" in s
    assert r["market"]["equal_weight_peak"]["day"] == "2020-03-17"
    assert r["market"]["association"]["evidence_weighted_drawdown"]["rank"][0] == pytest.approx(-0.12, abs=0.006)


def test_loop_example_and_other_learning_rules():
    ring = proof_checks.run()["loop_example"]
    assert ring["edges_at_035"] == 4 and ring["birth"] == pytest.approx(0.2043, abs=1e-4)
    assert ring["similarity_bar"][0] == pytest.approx([0.2889, 0.4], abs=1e-4)
    sens = json.loads((ROOT / "results/studies.json").read_text())["market"]["sensitivity"]
    z = sens["Ranked probability score"]
    assert [round(z[k], 3) for k in ("whole", "crisis", "calm")] == [0.026, 0.006, 0.033]
    assert [round(sens[f"Evidence to the power {p}"]["whole"], 3) for p in (0.5, 2)] == [0.036, 0.013]
