import Landscapes.Basic

/-! Shorter results of the supplement, and one claim made in a review. -/

open Finset

namespace Landscapes

/-- Section S2: when agents bet their forecast shares at common prices `c`, wealth shares follow Bayes' rule. -/
theorem wealth_shares {ι : Type*} [Fintype ι] {W p : ι → ℝ} {c : ℝ} (hc : 0 < c) (hW : 0 < ∑ j, W j) (k : ι) :
    W k * p k / c / ∑ j, W j * p j / c = W k / (∑ j, W j) * p k / ∑ j, W j / (∑ i, W i) * p j := by
  have e1 : ∑ j, W j * p j / c = (∑ j, W j * p j) / c := (Finset.sum_div _ _ _).symm
  have e2 : ∑ j, W j / (∑ i, W i) * p j = (∑ j, W j * p j) / ∑ i, W i := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2]
  by_cases h : ∑ j, W j * p j = 0
  · simp [h]
  · field_simp

/-- Section S8: log odds stay bounded along every orbit of the feedback map. -/
theorem log_odds_bounded {h p : ℕ → ℝ} {κ c : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hc : 0 < c)
    (hp : ∀ t, 0 ≤ p t ∧ p t ≤ 1) (hstep : ∀ t, h (t + 1) = (1 - κ) * h t + c * (2 * p t - 1)) (t : ℕ) :
    |h t| ≤ |h 0| + c / κ := by
  have hd : 0 < c / κ := div_pos hc hκ
  induction t with
  | zero => linarith
  | succ t ih =>
    have h1 : |h (t + 1)| ≤ (1 - κ) * |h t| + c := by
      rw [hstep]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - κ)]
      · rw [abs_mul, abs_of_pos hc]
        have : |2 * p t - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hp t).1, (hp t).2]
        nlinarith
    have h2 := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 - κ)
    have h3 : κ * (c / κ) = c := by field_simp
    nlinarith [mul_nonneg hκ.le (abs_nonneg (h 0))]

/-- Section S8: diversity of two models at distance `d` with log odds `h`. -/
theorem two_model_diversity (d h : ℝ) :
    2 * d * (1 / (1 + Real.exp (-h))) * (1 - 1 / (1 + Real.exp (-h))) = d / (2 * Real.cosh (h / 2) ^ 2) := by
  have hx := Real.exp_pos (h / 2)
  have e1 : Real.exp (-h) = (Real.exp (h / 2) * Real.exp (h / 2))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  rw [Real.cosh_eq, Real.exp_neg (h / 2), e1]
  set x := Real.exp (h / 2)
  have h1 : x * x + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Section S10: squared norm of one tent of a persistence landscape. -/
theorem tent_norm {b d : ℝ} (h : b ≤ d) : ∫ z in b..d, (max 0 (min (z - b) (d - z))) ^ 2 = (d - b) ^ 3 / 12 := by
  have hc : Continuous fun z : ℝ => (max 0 (min (z - b) (d - z))) ^ 2 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable b ((b + d) / 2))
    (hc.intervalIntegrable ((b + d) / 2) d)]
  have e1 : ∫ z in b..((b + d) / 2), (max 0 (min (z - b) (d - z))) ^ 2 = ∫ z in b..((b + d) / 2), (z - b) ^ 2 := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by linarith)] at hz
    show (max 0 (min (z - b) (d - z))) ^ 2 = (z - b) ^ 2
    rw [min_eq_left (by linarith [hz.2]), max_eq_right (by linarith [hz.1])]
  have e2 : ∫ z in ((b + d) / 2)..d, (max 0 (min (z - b) (d - z))) ^ 2 = ∫ z in ((b + d) / 2)..d, (d - z) ^ 2 := by
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [Set.uIcc_of_le (by linarith)] at hz
    show (max 0 (min (z - b) (d - z))) ^ 2 = (d - z) ^ 2
    rw [min_eq_right (by linarith [hz.1]), max_eq_right (by linarith [hz.2])]
  rw [e1, e2, intervalIntegral.integral_comp_sub_right (fun z => z ^ 2) b,
    intervalIntegral.integral_comp_sub_left (fun z => z ^ 2) d, integral_pow, integral_pow]
  push_cast; ring

/-- A review says that a clique complex has no loops exactly when its graph is chordal. A hub joined to a ring of five
refutes this. The ring has no chord, but every cycle (rim coefficients `r`, spoke coefficients `s`, zero boundary at
each rim vertex) is the boundary of a sum `t` of the five triangles. -/
theorem wheel_has_no_loops (r s : ZMod 5 → ZMod 2) (h : ∀ i, s i + r i + r (i - 1) = 0) :
    ∃ t : ZMod 5 → ZMod 2, (∀ i, t i = r i) ∧ ∀ i, t i + t (i - 1) = s i := by
  refine ⟨r, fun _ => rfl, fun i => ?_⟩
  have h2 : ∀ a b c : ZMod 2, a + b + c = 0 → b + c = a := by decide
  exact h2 _ _ _ (h i)

/-- The rim of five has no chord. -/
theorem rim_has_no_chord : ∀ i j : ZMod 5, i ≠ j → i ≠ j + 1 → j ≠ i + 1 → ¬ (i - j = 1 ∨ j - i = 1) := by decide

end Landscapes
