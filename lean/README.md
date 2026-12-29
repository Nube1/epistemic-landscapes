# Machine-checked proofs

These files state the results of the paper and its supplement in Lean 4 (v4.24.0, Mathlib v4.24.0) and prove them.
No file uses `sorry` or adds an axiom; `Axioms.lean` prints what each theorem rests on, and the workflow
`.github/workflows/lean.yml` fails if that changes.

To check them: install [elan](https://github.com/leanprover/elan), then in this folder run `lake exe cache get` and `lake build`.

Laws live on a finite outcome space, which covers every dictionary the paper computes. Theorem 1 and its
almost-sure form hold on any probability space. Distances and weights are real numbers, not floating point.

## Results of the paper

| Paper | Lean theorem | File |
|---|---|---|
| Theorem 1, finite-sample selection | `finite_sample_selection`, `selection_predictable_gap`, `almost_sure_selection`, `posterior_update` | Concentration, Predictable |
| Theorem 2, stability | `adequacy_interleaving`, `abs_hell_sub_le`, `hellSq_le_kl` (**part**, see below) | Barriers, Hellinger |
| Corollary 3, performative drift | `drift_step` (Hellinger bound; the diagram bound then follows from Theorem 2) | Hellinger |
| Proposition 4, joint stability | `complex_shift`, `same_edges` (**part**) | Barriers |
| Proposition 5, minimax death time | `IsDeath` is the definition; the elder rule is cited (**part**) | Barriers |
| Proposition 6, meaning of a long bar | `long_bar`, `kl_floor`, `reach_shift` (**part**: persistence of the bar uses the cited theorem) | Barriers |
| Proposition 7, basin contraction | `lifetime_antitone_iff`, `lifetime_antitone`, `distance_rate`, `bar_rate` (differentiable birth and death) | Barriers, Drift |
| Theorem 8, ultrametric form and duplicates | `exists_scale`, `IsScale.ultra`, `diversity_eq_integral`, `duplicate_invariance`, `diversity_mono`, `largest_ultrametric`, `entropy_of_split` | Scale, Layers, Review9 |
| Theorem 9, joint stability of diversity | `hellinger_diversity_stability` | Scale |
| Theorem 10, merge identity | `merge_identity`, `cross_pairs_scale`, `diversity_bounds`, `diversity_le`, `diversity_max`, `diversity_vanishes` | Merge, Review9 |
| Theorem 11, selection and diversity | `selection_identity`, `leader_threshold`, `finite_change`, `no_rise_of_shift` | Selection, Threshold |
| Theorem 12, dictionary replacement | `dictionary_replacement` | Scale |
| Theorem 13, concavity | `diversity_concave`, `diversity_strictly_concave`, `concavity_identity` | Layers |
| Theorem 14, feedback stability | `feedback_stability`, `unique_fixed_point`, `general_stable`, `general_unstable_above`, `general_unstable_below`, `herding_stability` | Dynamics, Feedback, Review8 |
| Proposition 15, robust loss | `robust_loss` | Risk |
| Theorem 16, sharp envelope | `event_envelope`, `envelope_attained` | Risk, Envelope |
| Proposition 17, diversity does not tighten it | `diversity_does_not_tighten` | Envelope |
| Proposition 18, pooled errors | `pooling_identity`, `pooling_bound`, `pooling_gain`, `gain_over_best` | Risk, Review9 |
| Proposition 19, correlation | `correlation_distance`, `equal_edges_mean`, `small_edges_mean` | Correlation |

From the supplement alone: `wealth_shares`, `log_odds_bounded`, `two_model_diversity`, `tent_norm` (Extras);
`allocation_exists_unique`, `two_model_allocation` (Envelope); `mean_hellinger_error`, `hellinger_radius` (Estimation);
`horizon_bound` (Concentration); `line_cycle_has_chord`, `ring_edges`, `ring_has_loop` (Loops).

## What is cited and not proved here

Mathlib has no persistence modules, barcodes or bottleneck distance. Three steps therefore rest on the literature:

1. The algebraic stability theorem, which turns an interleaving into a bottleneck bound (Theorem 2, Corollary 3,
   Proposition 4, last part of Proposition 6). Lean proves the interleaving.
2. The elder rule, which pairs a birth with the level where its component meets an older one (Propositions 5 and 19).
3. The homotopy argument that points on a line have no higher homology. Lean proves that no cycle of four or more such
   points lacks a chord.

Two further limits. `general_unstable_below` leaves out the single case where both adjustment speeds equal one.
The market example and the simulations are checked by `tests/` and `scripts/proof_checks.py`, not by Lean.
