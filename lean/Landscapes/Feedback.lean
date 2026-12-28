import Landscapes.Basic

/-! Theorem 14 and the interval for a general response: fixed point and spectral conditions. -/

namespace Landscapes

/-- The two Schur conditions are the two ends of the interval printed in the paper. -/
theorem stability_interval {κ l c s : ℝ} (hl : 0 < l) (hc : 0 < c) :
    (0 < l * (κ + 2 * c * s) ∧ (1 - κ) * (1 - l) + 2 * c * l * s < 1) ↔
    (-κ / (2 * c) < s ∧ s < (κ + l - κ * l) / (2 * c * l)) := by
  rw [div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  constructor
  · rintro ⟨h1, h2⟩
    have := pos_of_mul_pos_of_pos_left h1 hl.le
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor
    · exact mul_pos hl (by nlinarith)
    · nlinarith

/-- The third Schur condition follows from the first. -/
theorem third_condition {κ l c s : ℝ} (hκ : κ ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1) (h : 0 < κ + 2 * c * s) :
    0 < (2 - κ) * (2 - l) + 2 * c * l * s := by
  nlinarith [mul_pos hl h]

/-- Both roots of `x² - T x + Δ` lie inside the unit circle under the Schur conditions. -/
theorem roots_inside {T Δ : ℝ} (h1 : 0 < 1 - T + Δ) (h2 : 0 < 1 + T + Δ) (h3 : Δ < 1) (z : ℂ)
    (hz : z ^ 2 - (T : ℂ) * z + (Δ : ℂ) = 0) : z.re ^ 2 + z.im ^ 2 < 1 := by
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at hr hi
  set x := z.re
  set y := z.im
  by_cases hy : y = 0
  · rw [hy] at hr ⊢
    have hp : x * (T - x) = Δ := by linarith
    by_contra hge
    push_neg at hge
    have hx : 1 ≤ x ∨ x ≤ -1 := by
      by_contra hcon
      push_neg at hcon
      nlinarith [hcon.1, hcon.2]
    rcases hx with hx | hx
    · have e : 0 < (1 - x) * (1 - (T - x)) := by nlinarith
      have hx1 : 1 < x := lt_of_le_of_ne hx fun h => by rw [← h] at e; simp at e
      have : 1 < T - x := by by_contra hc; push_neg at hc; nlinarith
      nlinarith
    · have e : 0 < (1 + x) * (1 + (T - x)) := by nlinarith
      have hx1 : x < -1 := lt_of_le_of_ne hx fun h => by rw [h] at e; simp at e
      have : T - x < -1 := by by_contra hc; push_neg at hc; nlinarith
      nlinarith
  · have hT : T = 2 * x := by
      have : y * (2 * x - T) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hy
      · linarith
    rw [hT] at hr
    nlinarith

/-- The only fixed point of the two-model system has equal weights. -/
theorem unique_fixed_point {κ c β h p : ℝ} (hκ : 0 < κ) (hc : 0 < c) (hβ : 0 < β)
    (e1 : κ * h = c * (2 * p - 1)) (e2 : p = 1 / 2 - β * Real.tanh (h / 2)) : h = 0 ∧ p = 1 / 2 := by
  have e3 : κ * h = -(2 * c * β) * Real.tanh (h / 2) := by rw [e1, e2]; ring
  have hcb : 0 < 2 * c * β := by positivity
  have ht : ∀ x : ℝ, 0 < x → 0 < Real.tanh x := fun x hx => by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)
  have h0 : h = 0 := by
    rcases lt_trichotomy h 0 with hn | hz | hpos
    · have := ht (-(h / 2)) (by linarith)
      rw [Real.tanh_neg] at this
      nlinarith [mul_pos hκ (neg_pos.mpr hn), mul_pos hcb this]
    · exact hz
    · nlinarith [mul_pos hκ hpos, mul_pos hcb (ht (h / 2) (by linarith))]
  refine ⟨h0, ?_⟩
  rw [e2, h0]; simp

end Landscapes
