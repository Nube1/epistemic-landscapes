# Persistent Homology of Epistemic Landscapes

Paper, proofs, code and results for "Persistent Homology of Epistemic Landscapes: Model Monoculture and
Performative Drift in Financial Markets", by Ronald R. Mahomane and Johnny Mahlangu.
The paper is a draft and has not been submitted.

**Question.** How varied are the forecasting models that a market relies on, once near-copies are counted as one?

Most of the tools are known. The paper combines them for weighted forecasts, and its claims are about measurement.

**Main results**

- A measure of diversity that ignores duplicated models, can be computed from a minimum spanning tree and changes
  little when the models or their weights change little.
- A long bar in the model landscape means that a better model can be reached only through a worse one. The rate at which
  its length changes has an explicit formula.
- Selection by evidence can raise diversity before lowering it. The paper gives a condition for each case.
- No level of diversity by itself bounds the probability of a loss.
- In our simulations the mean pairwise distance detects monoculture with fewer observations than component diversity.
- For eight models of daily S&P 500 returns, the models were far apart in late 2008 and in March 2020 while the ones
  the evidence favoured were almost identical. The same contrast appears on volatile
  days in most of 25 markets, and we found no clear evidence in any of them that low
  diversity comes before larger falls.

## Further analyses

[`analysis/`](analysis/README.md) has a graph for each theorem that compares the bound with what happens, a map of the proofs,
and the market example repeated in 25 markets from 1954 to 2026.

![Diversity on volatile days](analysis/figures/markets_stress.png)

In all 25 markets the models are farther apart on the most volatile days, and in 23 of them the evidence-weighted diversity is
lower. The second result is clear in nine of them. We found no clear evidence
that low diversity comes before larger falls once volatility is allowed for.

## Where things are

| In the paper | Code | Results |
|---|---|---|
| Sections 6.2 to 6.7: Experiments 1 to 6 | `python/epilandscapes/experiments.py` | `results/summary.json` and one table per experiment |
| Section 4.2, Section 6.8 and the scaling of jumps in Section 6.4 | `python/epilandscapes/studies.py` | `results/selection.csv`, `comparison.csv`, `studies.json` |
| Sections 7.1 and 7.2: the S&P 500 example | `python/epilandscapes/market.py`, `market_models.py`, `studies.py` | `results/market.json`, `market_diversity.csv`, `market_band.csv` |
| Proofs | `paper/supplement.tex` | |
| Proofs checked by computer | `lean/` | `lean/README.md` lists them |
| Sections S5 and S11.2, graphs for each theorem, map of the proofs | `python/epilandscapes/theorems.py`, `scripts/proof_map.py` | `analysis/`, `results/theorems.json`, `proof_map.json` |
| Section 7.3 and Section S13: 25 markets | `python/epilandscapes/markets.py`, `sources.py` | `analysis/`, `results/markets*.csv` |
| Numerical checks of the proofs | `scripts/proof_checks.py` | `results/proof_checks.json` |

The kernels are in C++ (`cpp/`). `python/epilandscapes/reference.py` holds plain Python versions that the tests
compare them with.

## Build and run

You need a C++17 compiler (GCC or Clang), CMake and Python 3.10 or later. LaTeX is needed only for the PDFs.

```
make install     # build and install the package
make test        # C++ and Python tests
make results     # write results/ and every figure again
make analysis    # graphs for each theorem and the map of the proofs
make markets     # the 25 markets; downloads the prices
make paper       # build paper/main.pdf and paper/supplement.pdf
make overleaf    # one zip for Overleaf in dist/
make journal     # the submission files for Mathematical Finance in dist/journal/
```

The index values in the paper come inside the open-source package skfolio. The 25 markets use public files that the code
downloads; `analysis/README.md` lists them. No source data are stored here.
