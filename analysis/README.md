# Further analyses

This page holds two sets of analyses: a numerical study of the theorems, and the market example repeated in 25 markets.
Section 7.3 of the paper and Section S13 of the supplement report the main results of the second. All of it can be run again with the commands at the end.

- [Do the theorems hold, and how close are the bounds?](#1-the-theorems)
- [What rests on what in the proofs?](#2-the-proofs)
- [Does the S&P 500 example hold in other markets?](#3-many-markets)

## Summary

1. No bound was broken in any random case, and every exact formula agrees with a second, unrelated computation up to rounding.
2. The bounds differ a great deal in how close they come. Theorems 2 and 16 are reached. Theorems 9 and 12 hold with much
   room to spare, so a sharper version of them may exist.
3. The pattern of 2008 in the paper appears in other markets too. In all 25 markets the models are farther apart on the most volatile days, and
   in 23 of them the evidence-weighted diversity is lower on those days, clearly so in nine.
4. We found no clear evidence in any of the 25 markets that low diversity comes before larger falls, once volatility is
   allowed for. A weak link cannot be ruled out.

---

## 1. The theorems

The studies draw models and weights at random and compare what happens with what the theorem allows. They illustrate the
theorems and would show a mistake in a constant. The proofs are in `paper/supplement.tex` and `lean/`.

### All bounds on one scale

![Tightness of every bound](figures/tightness.png)

Each row divides the value found by the bound. The box holds the middle half of the cases, the whiskers run from the 5th to
the 95th percentile and the diamond is the largest value found. A diamond on the dashed line means that the bound is reached
and cannot be improved. Theorems 9 and 12 stay below about half of their bounds. Random draws need not include the worst
case, so this suggests that they can be sharpened and does not prove it. Table: `results/theorem_tightness.csv`.

### Exact formulas

![Identities](figures/identities.png)

Nine results are equalities. Each side was computed separately for 1,000 random dictionaries. The largest difference is below
10<sup>-15</sup>, the size of rounding errors.

### Theorem 1: selection

![Theorem 1](figures/theorem01_selection.png)

(a) The log odds of the true model grow at a steady rate. At any chosen number of observations at most 5% of paths may lie
below the solid line; about 0.2% do at 2,000. A single path can cross the line at some earlier time, because the theorem speaks
about one time at once. (b) The theorem also covers an advantage that varies at random. In the second design the true model is
expected to lose ground on 36% of days, and the bound holds with the same room to spare.

### Theorem 2 and Proposition 6: stability

![Theorem 2](figures/theorem02_stability.png)

(a) The persistence diagram never moves farther than the data law, and often moves nearly as far. (b) The two bounds in terms of
the KL divergence. (c) A bar keeps at least the length that Proposition 6 promises. Bars shorter than twice the movement of the
data law can vanish.

### Proposition 7: when a bar shrinks

![Proposition 7](figures/theorem07_contraction.png)

A bar is born at the level of one model, `i`, and ends at the level of another, `b`, the worst model on the best path from `i` to something
better. Its length is the distance of `b` from the data law minus the distance of `i`. If the data law `p` moves at velocity `v`, the distance `d` of
a model `m` moves at the rate

$$\dot d = -\frac{1}{4d}\sum_x v_x\sqrt{m_x/p_x},$$

so the rate of the bar is this expression for `b` minus the same expression for `i`. The bar shrinks exactly when its end rises no faster than its
birth. Both directions and the formula are proved in `lean/Landscapes/Drift.lean`.

(a) The three models of Section 3 of the paper while the data law moves. The bar first grows and then shrinks, although its birth level falls and
rises in both halves. At the middle the two outer models change places. (b) The formula agrees with the slope measured from the bar. (c) The same
comparison for 3,000 bars in random dictionaries. The largest difference is below 10<sup>-8</sup> and the sign is always right. The
bars come from the C++ program, which does not use the formula.

### Theorems 9, 10 and 12: changes in models and weights

![Theorems 9, 10 and 12](figures/theorem09_12_changes.png)

(a) Models and weights both move. (b) Every model is replaced by two near copies and a newcomer is added. (c) Diversity against
its largest possible value for the same weights and diameter. The first two bounds hold with much room to spare.

### Theorem 11: when learning lowers diversity

![Theorem 11](figures/theorem11_direction.png)

(a) The share of random cases in which a gain by the leading model raises diversity. Above the line it never happens, in line with
the theorem. White areas below the line show that the condition is sufficient and in many settings stronger than needed.
(b) Three paths with the same evidence. Diversity rises first only when the leader starts from a small weight.

### Theorem 13: concavity

![Theorem 13](figures/theorem13_concavity.png)

(a) Diversity for every division of weight among three models, two of which are similar. The largest value gives nearly half of the
weight to the model that stands alone. (b) A mixture of two sets of weights is more diverse than the average of the two, by exactly
the amount in the theorem.

### Theorem 14: feedback

![Theorem 14](figures/theorem14_feedback.png)

(a) Each point of the plane is one simulated system. It settles below the curve and does not settle above it. Theorem and simulation
agree in all 3,398 settings that are not on the curve itself. (b) 20,000 systems with other responses. The spectral radius passes one
exactly at the two limits in the paper.

### Theorem 16, Propositions 15 and 17: losses

![Theorem 16](figures/theorem16_risk.png)

(a) Laws near a stress law fill the area below the sharp bound and reach it. The simpler linear bound is safe and looser. (b) Rare
events are the most sensitive: a law at Hellinger distance .1 can make an event of probability .001 about 30 times as likely.
(c) Dictionaries with any diversity from 0 to .8 have the same worst case.

### Proposition 18: averaging forecasts

![Proposition 18](figures/theorem18_pooling.png)

Averaging gains at most what the distances between the models allow. The average beats a model drawn at random in
more than 99% of these cases. It beats the best model in 60% of them, and otherwise loses to it.

### Estimation error and Proposition 19

![Estimation error](figures/estimation_error.png)
![Proposition 19](figures/theorem19_correlation.png)

The error in estimating a law falls in proportion to the number of observations, at about a quarter of the bound in large samples.
The mean edge of a correlation tree stays below its bound and reaches it when all correlations are equal.

Proposition 4 and Corollary 3 are checked through
Theorem 2 only.

---

## 2. The proofs

![Shared proof steps](figures/proof_map.png)

The number in each cell counts the Lean definitions and theorems that two results share, so dark cells mark results with a common
core. A circle marks pairs in which one proof in the paper cites the other. There are two main groups: results on diversity
(Theorems 8 to 13) and results on risk and pooling (Propositions 15, 17, 18 and Theorem 16), which share the geometry of the
Hellinger distance with the stability results. Theorem 14 and Propositions 7 and 19 stand alone.

![Size of each proof](figures/proof_effort.png)

The bars count everything that a result needs, back to Lean's library. Hatched results rest on a theorem on persistence modules that
Lean's library does not have. The library `lean/` holds 219 theorems and 49 definitions, and none of them assumes anything
beyond Lean's three standard axioms. The counts come from reading the names in each proof, so steps that Lean finds by itself are missed.

---

## 3. Many markets

### Which markets

![Data](figures/markets_data.png)

We looked at 37 daily series that can be downloaded freely: 12 equity indices, 22 currencies against the US dollar and three
commodities. The choice used the data alone and was made before any diversity was computed.

1. The price must float: from the first day used, fewer than 5% of changes are zero in every block of 1,000 days. This removes managed
   currencies, and early gold and natural gas prices that repeat from day to day. The Danish krone is left out because it is tied to the euro.
2. At least 5,000 days can be forecast, with no gap longer than 14 days.
3. Depth is the rank by years plus the rank by falls of 20% or more. We show in detail the four deepest equity indices, the three deepest
   currencies and the deepest commodity.

Twenty-five markets pass, with 215,323 days of forecasts. The S&P 500 (from 1954) and Brent crude oil (41 falls) offer the most.
The rand is among the 25. The table is `results/markets_screen.csv`.

The eight models, the discount factor and the 1,000 days kept back are those of the paper. Each series is first scaled by the
standard deviation of its first 1,000 changes, so that the same bins fit all of them.

### Diversity over time in the eight deepest markets

![Paths](figures/markets_paths.png)

Shaded months are the 5% with the highest volatility. The dashed line, which gives each model equal weight, jumps in most of them. The
solid line, which weights the models by evidence, tends to fall. The dashed line can also be high in calm years after a crisis, as for the NASDAQ
from 2003 to 2006, because models with a long memory still expect the old volatility.

### Volatile days against all other days

![Stress](figures/markets_stress.png)

The points give the mean on the 5% most volatile days minus the mean on other days, and the lines are 95% intervals from a bootstrap that
draws blocks of 250 days. A filled point has an interval without zero. (a) The models are farther apart on volatile days in all 25
markets, and clearly so in 22. (b) Evidence-weighted diversity is lower on those days in 23 markets, clearly so in nine, and in none is it
clearly higher. The paper reports this pattern for the S&P 500 in 2008 and 2020. It appears in currencies and oil as well.

The pattern belongs to extreme days. Over all days the rank correlation between equal-weight diversity and volatility is slightly
negative in most markets (`results/markets.csv`).

### Does low diversity come before falls?

![Falls](figures/markets_falls.png)

Each point is the rank correlation between diversity today and the largest fall over the next 21 days, with current volatility held fixed. If
monoculture came before losses, the points would lie to the left. None lies clearly to the left. Two of 25 lie clearly to the right for
evidence weights, and one for equal weights, which is about what chance gives when 25 intervals are read at 95%. The finding for the S&P 500 in the paper
is repeated here, and a weak link could still be present. For a currency a fall is a loss against the dollar.

### Which models the evidence favours

![Weights](figures/markets_weights.png)

The asymmetric GARCH model leads in all ten equity indices, where losses raise volatility more than gains. In currencies no model
leads by much and the weights are more even. The two slow Gaussian models and past returns get little weight anywhere.

### Do markets move together?

![Comovement](figures/markets_comovement.png)

Below the diagonal, equal-weight diversity moves together within equities and within currencies, with a mean correlation of .36 over
all pairs. Above it, evidence-weighted diversity is less related across markets, with a mean of .17. The spread of the models thus has a common part, while
the evidence that picks among them is mostly local.

### When the models were farthest apart

![Peaks](figures/markets_peaks.png)

The three highest months of equal-weight diversity in each market, at least two years apart. Autumn 2008 to early 2009 is among them in
20 of 25 markets. Others are local: the pound after the vote of June 2016, the Swiss franc after its cap against the euro ended in January 2015, and the
rand in 1998 and 2001. The shaded bands mark 1987, 2008 and 2020.

### Limits

- The 25 markets are not independent, so 25 results are worth fewer than 25 separate ones.
- The equity series other than the S&P 500 end in 2015, because that is where the free source ends.
- 93 of the 2,598 yearly GARCH fits, mostly for the Swiss franc and the pound, end at the limit where a shock to volatility never fades. In the cases we
  checked, the likelihood was as good as that of a second fit.
- As in the paper, the weights measure evidence. No data show which models investors used.

### Sources

| Series | Source |
|---|---|
| Equity indices and gold | R package [qrmdata](https://github.com/cran/qrmdata) by M. Hofert, K. Hornik and A. J. McNeil (GPL) |
| S&P 500 after 2015 | Python package skfolio, as in the paper |
| Currencies | Federal Reserve Board, release H.10, through [datasets/exchange-rates](https://github.com/datasets/exchange-rates) |
| Brent crude oil and natural gas | US Energy Information Administration, through [oil-prices](https://github.com/datasets/oil-prices) and [natural-gas](https://github.com/datasets/natural-gas) |

No price is stored here. The code downloads fixed versions of these files.

## Run it again

```
make analysis    # sections 1 and 2, about 10 seconds
make markets     # section 3, downloads the prices, about 10 minutes
```
