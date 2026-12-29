# Changelog

## Unreleased

- `make journal` writes the manuscript and the supplement to separate folders, each with its own figures.
- Section 7 now presents the 25 markets as the application and the S&P 500 as the case studied in detail, with a new table
  by type of market. The results for all markets are in Section 7.4.
- The claims in the abstract, the introduction, Section 7.4 and the conclusion are more cautious. The theorems and the
  results have not changed.
- The paper names the corresponding author and states that there was no funding and no conflict of interest.

## 1.1.2 (29 December 2026)

- Proposition 7 has a numerical study and a formula for the rate of a bar, and `lean/` proves the formula and the converse.
  The paper states the stronger proposition, and Section S5 of the supplement has the graph.

## 1.1.1 (29 December 2026)

- `analysis/` holds a graph for each theorem, a map of the proofs and the market example in 25 markets.
- The paper has a new Section 7.3 on the 25 markets, and the supplement has a new Section S13 and a comparison of the
  bounds with random cases. The earlier results have not changed.
- The authors are Ronald R. Mahomane and Johnny Mahlangu.
- Figure 9 has larger labels and a corrected title on panel (b). The supplement's tables are numbered S1 and S2.

## 1.1.0 (29 December 2026)

- `lean/` holds proofs of the paper's results in Lean 4. `lean/README.md` names the three steps that are cited instead.
- The supplement answers two further reviews: the dominating measure, random dictionaries, the two selection rates,
  identical laws and the bottleneck formula.
- After an eighth review, Theorem 11 has a lower threshold for the leading weight and a third part that needs only the
  weights before and after an update. Theorem 1 now also covers a gap that varies in time.
- After a ninth review, Proposition 18 also limits the gain of the pooled forecast over the best single model.
- After a tenth review, the gap in Theorem 1 may be random as well as varying. The prose of both papers has been revised
  throughout, with a shorter abstract and a new conclusion. No reported number changed.
- The paper is laid out for *Mathematical Finance*: an abstract of under 200 words, references in APA style, notes under
  the tables and key points for practitioners. The plan for later empirical work moved to Section S12 of the supplement.
  `make journal` builds the submission files.

## 1.0.0 (29 December 2026)

- First version of this repository. The paper and its code were part of `epistemic-arbitrage-series` up to v0.9.1.
  Only the code that this paper uses was moved. The results are unchanged.
