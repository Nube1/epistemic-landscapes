import Landscapes.Hellinger

/-! The numbers that the reviews dispute, checked exactly. -/

namespace Landscapes

def w₀ : Fin 3 → ℝ := ![0.4, 0.5, 0.1]
def w₁ : Fin 3 → ℝ := ![0.5, 0.2, 0.3]
/-- The distances of the review's example, and the scales at which its models connect. -/
def dR : Fin 3 → Fin 3 → ℝ := ![![0, 0.1, 0.9], ![0.1, 0, 0.85], ![0.9, 0.85, 0]]
def uR : Fin 3 → Fin 3 → ℝ := ![![0, 0.1, 0.85], ![0.1, 0, 0.85], ![0.85, 0.85, 0]]

/-- The review takes the direct distance .9 between models 1 and 3. The path through model 2 connects them at .85. -/
theorem review_scale : min (dR 0 2) (max (dR 0 1) (dR 1 2)) = uR 0 2 := by
  simp [dR, uR]; norm_num

/-- Component diversity rises from .193 to .377, not from .197 to .392; those are mean pairwise distances. -/
theorem review_values :
    diversity uR w₀ = 0.193 ∧ diversity uR w₁ = 0.377 ∧ diversity dR w₀ = 0.197 ∧ diversity dR w₁ = 0.392 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [diversity, uR, dR, w₀, w₁, Fin.sum_univ_three] <;> norm_num

/-- The step is one Bayesian update: the likelihoods 1.25, .4 and 3 take `w₀` to `w₁`. -/
theorem review_step : ∀ i, w₁ i = w₀ i * (![1.25, 0.4, 3] : Fin 3 → ℝ) i /
    ∑ j, w₀ j * (![1.25, 0.4, 3] : Fin 3 → ℝ) j := by
  intro i; fin_cases i <;> simp [w₀, w₁, Fin.sum_univ_three] <;> norm_num

def P' : Fin 3 → ℝ := ![0.98, 0.011, 0.009]
def M1 : Fin 3 → ℝ := ![0.64, 0.35, 0.01]
def M3 : Fin 3 → ℝ := ![0.64, 0.01, 0.35]

theorem kl3 (a b c x y z : ℝ) : kl ![a, b, c] ![x, y, z]
    = a * Real.log (a / x) + b * Real.log (b / y) + c * Real.log (c / z) := by
  unfold kl; rw [Fin.sum_univ_three]; rfl

/-- The KL advantage of `M₁` over `M₃` at `P'` is exactly `.002 log 35`. -/
theorem kl_advantage : kl P' M3 - kl P' M1 = 0.002 * Real.log 35 := by
  unfold P' M1 M3
  rw [kl3, kl3]
  have h : ∀ {a x : ℝ}, 0 < a → 0 < x → Real.log (a / x) = Real.log a - Real.log x :=
    fun ha hx => Real.log_div ha.ne' hx.ne'
  rw [h (by norm_num : (0:ℝ) < 0.98) (by norm_num : (0:ℝ) < 0.64),
    h (by norm_num : (0:ℝ) < 0.011) (by norm_num : (0:ℝ) < 0.01),
    h (by norm_num : (0:ℝ) < 0.009) (by norm_num : (0:ℝ) < 0.35),
    h (by norm_num : (0:ℝ) < 0.011) (by norm_num : (0:ℝ) < 0.35),
    h (by norm_num : (0:ℝ) < 0.009) (by norm_num : (0:ℝ) < 0.01),
    show (35:ℝ) = 0.35 / 0.01 by norm_num, h (by norm_num) (by norm_num)]
  ring

/-- So it is about .0071 and positive, as printed; a review computes -.008. -/
theorem kl_advantage_value : 0.0070 < kl P' M3 - kl P' M1 ∧ kl P' M3 - kl P' M1 < 0.0072 := by
  rw [kl_advantage]
  have hlo : (7:ℝ) < Real.log (35 ^ 2) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    calc Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 2.7182818286 ^ 7 := pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      _ < 35 ^ 2 := by norm_num
  have hhi : Real.log (35 ^ 5) < (18:ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    calc (35:ℝ) ^ 5 < 2.7182818283 ^ 18 := by norm_num
      _ < Real.exp 1 ^ 18 := pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
      _ = Real.exp 18 := by rw [← Real.exp_nat_mul]; norm_num
  rw [Real.log_pow] at hlo hhi
  push_cast at hlo hhi
  constructor <;> linarith

end Landscapes
