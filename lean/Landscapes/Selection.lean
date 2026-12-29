import Landscapes.Basic

/-! Theorem 11: when selection by evidence lowers diversity. -/

open Finset

namespace Landscapes

variable {ι : Type*} [Fintype ι]

/-- First part, in derivative form: along a selection path the rate of change of diversity is twice the
covariance between the score and the distance from the rest. -/
theorem hasDerivAt_diversity {u : ι → ι → ℝ} (hu : ∀ i j, u i j = u j i) {p : ℝ → ι → ℝ} {z : ι → ℝ} {s : ℝ}
    (hp : ∀ i, HasDerivAt (fun t => p t i) (p s i * (z i - mean (p s) z)) s) :
    HasDerivAt (fun t => diversity u (p t)) (2 * cov (p s) z (meanDist u (p s))) s := by
  have h : HasDerivAt (fun t => ∑ i, ∑ j, p t i * p t j * u i j)
      (∑ i, ∑ j, (p s i * (z i - mean (p s) z) * p s j + p s i * (p s j * (z j - mean (p s) z))) * u i j) s :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ((hp i).fun_mul (hp j)).mul_const (u i j)
  have a : ∑ i, ∑ j, p s i * (z i - mean (p s) z) * p s j * u i j = cov (p s) z (meanDist u (p s)) := by
    unfold cov meanDist
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have b : ∑ i, ∑ j, p s i * (p s j * (z j - mean (p s) z)) * u i j = cov (p s) z (meanDist u (p s)) := by
    rw [Finset.sum_comm, ← a]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hu j i]; ring
  refine HasDerivAt.congr_deriv (f := fun t => diversity u (p t)) h ?_
  rw [two_mul]
  nth_rewrite 1 [← a]
  rw [← b, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The path from the prior (`s = 0`) to the posterior (`s = 1`) with log likelihoods `z`. -/
noncomputable def tilt (p z : ι → ℝ) (s : ℝ) (i : ι) : ℝ :=
  p i * Real.exp (s * z i) / ∑ j, p j * Real.exp (s * z j)

variable [Nonempty ι]

theorem partition_pos {p : ι → ℝ} (hp : ∀ i, 0 < p i) (z : ι → ℝ) (s : ℝ) :
    0 < ∑ j, p j * Real.exp (s * z j) :=
  Finset.sum_pos (fun j _ => mul_pos (hp j) (Real.exp_pos _)) Finset.univ_nonempty

theorem tilt_pos {p : ι → ℝ} (hp : ∀ i, 0 < p i) (z : ι → ℝ) (s : ℝ) (i : ι) : 0 < tilt p z s i :=
  div_pos (mul_pos (hp i) (Real.exp_pos _)) (partition_pos hp z s)

theorem tilt_sum {p : ι → ℝ} (hp : ∀ i, 0 < p i) (z : ι → ℝ) (s : ℝ) : ∑ i, tilt p z s i = 1 := by
  unfold tilt
  rw [← Finset.sum_div]
  exact div_self (partition_pos hp z s).ne'

omit [Nonempty ι] in
theorem tilt_zero {p : ι → ℝ} (h1 : ∑ i, p i = 1) (z : ι → ℝ) : tilt p z 0 = p := by
  funext i; simp [tilt, h1]

theorem hasDerivAt_tilt {p : ι → ℝ} (hp : ∀ i, 0 < p i) (z : ι → ℝ) (s : ℝ) (i : ι) :
    HasDerivAt (fun t => tilt p z t i) (tilt p z s i * (z i - mean (tilt p z s) z)) s := by
  have hZ := partition_pos hp z s
  have hn : ∀ j, HasDerivAt (fun t : ℝ => p j * Real.exp (t * z j)) (p j * (Real.exp (s * z j) * z j)) s := by
    intro j
    have h1 : HasDerivAt (fun t : ℝ => t * z j) (z j) s := by
      simpa using (hasDerivAt_id s).mul_const (z j)
    exact h1.exp.const_mul (p j)
  have hd : HasDerivAt (fun t : ℝ => ∑ j, p j * Real.exp (t * z j))
      (∑ j, p j * (Real.exp (s * z j) * z j)) s := HasDerivAt.fun_sum fun j _ => hn j
  have hm : mean (tilt p z s) z = (∑ j, p j * (Real.exp (s * z j) * z j)) / ∑ j, p j * Real.exp (s * z j) := by
    unfold mean tilt
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  have key : ∀ a e w S T : ℝ, S ≠ 0 → (a * (e * w) * S - a * e * T) / S ^ 2 = a * e / S * (w - T / S) := by
    intro a e w S T hS
    field_simp
  refine HasDerivAt.congr_deriv (f := fun t => tilt p z t i) ((hn i).fun_div hd hZ.ne') ?_
  rw [hm]
  unfold tilt
  exact key _ _ _ _ _ hZ.ne'

/-- The leader's weight never falls along the path. -/
theorem leader_weight_mono {p z : ι → ℝ} (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) {k : ι}
    (hz : ∀ j, z j ≤ z k) {s : ℝ} (hs : 0 ≤ s) : p k ≤ tilt p z s k := by
  unfold tilt
  rw [le_div_iff₀ (partition_pos hp z s)]
  refine mul_le_mul_of_nonneg_left ?_ (hp k).le
  calc ∑ j, p j * Real.exp (s * z j) ≤ ∑ j, p j * Real.exp (s * z k) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hz j) hs)) (hp j).le
    _ = Real.exp (s * z k) := by rw [← Finset.sum_mul, h1, one_mul]

omit [Nonempty ι] in
/-- Above the threshold every competitor is farther from the rest than average, so the covariance is negative. -/
theorem cov_neg_of_leader [DecidableEq ι] {u : ι → ι → ℝ} {p z : ι → ℝ} {k : ι} {a b : ℝ}
    (hdiag : ∀ i, u i i = 0) (hsymm : ∀ i j, u i j = u j i) (hult : ∀ i j l, u i j ≤ max (u i l) (u l j))
    (ha : 0 < a) (hlo : ∀ j, j ≠ k → a ≤ u k j) (hhi : ∀ j, j ≠ k → u k j ≤ b)
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hz : ∀ j, j ≠ k → z j < z k) (hne : ∃ j, j ≠ k)
    (hthr : b * (1 - p k ^ 2) ≤ a * p k) : cov p z (meanDist u p) < 0 := by
  obtain ⟨j0, hj0⟩ := hne
  have hbpos : 0 < b := ha.trans_le ((hlo j0 hj0).trans (hhi j0 hj0))
  have hnn : ∀ i l, 0 ≤ u i l := by
    intro i l
    have := hult i i l
    rw [hdiag i, hsymm l i, max_self] at this
    exact this
  have hkb : ∀ j, u k j ≤ b := by
    intro j
    by_cases h : j = k
    · rw [h, hdiag]; exact hbpos.le
    · exact hhi j h
  have hb : ∀ i j, u i j ≤ b := by
    intro i j
    refine (hult i j k).trans (max_le ?_ (hkb j))
    rw [hsymm]; exact hkb i
  have row : ∀ i, meanDist u p i ≤ b * (1 - p i) := by
    intro i
    have hterm : ∀ j, p j * u i j ≤ p j * b - (if j = i then p j * b else 0) := by
      intro j
      by_cases h : j = i
      · rw [if_pos h, h, hdiag]; simp
      · rw [if_neg h, sub_zero]; exact mul_le_mul_of_nonneg_left (hb i j) (hp j).le
    calc meanDist u p i ≤ ∑ j, (p j * b - (if j = i then p j * b else 0)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = b * (1 - p i) := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul, h1, Finset.sum_ite_eq' Finset.univ i (fun j => p j * b)]
          simp only [Finset.mem_univ, if_true]; ring
  have hsq : p k ^ 2 < ∑ i, p i ^ 2 :=
    Finset.single_lt_sum hj0 (Finset.mem_univ k) (Finset.mem_univ j0) (pow_pos (hp j0) 2)
      fun i _ _ => (pow_pos (hp i) 2).le
  have hD : mean p (meanDist u p) < b * (1 - p k ^ 2) := by
    calc mean p (meanDist u p) ≤ ∑ i, p i * (b * (1 - p i)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (hp i).le
      _ = b * (1 - ∑ i, p i ^ 2) := by
          have : ∀ i, p i * (b * (1 - p i)) = b * p i - b * p i ^ 2 := fun i => by ring
          simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]; ring
      _ < b * (1 - p k ^ 2) := by
          apply mul_lt_mul_of_pos_left _ hbpos
          linarith
  have hv : ∀ j, j ≠ k → mean p (meanDist u p) < meanDist u p j := by
    intro j hj
    have hge : p k * u j k ≤ meanDist u p j :=
      Finset.single_le_sum (f := fun l => p l * u j l) (fun l _ => mul_nonneg (hp l).le (hnn j l)) (Finset.mem_univ k)
    have : a * p k ≤ p k * u j k := by
      rw [mul_comm a, hsymm j k]; exact mul_le_mul_of_nonneg_left (hlo j hj) (hp k).le
    linarith
  have e : cov p z (meanDist u p) = ∑ i, p i * (z i - z k) * (meanDist u p i - mean p (meanDist u p)) := by
    have hexp : ∀ i, p i * (z i - z k) * (meanDist u p i - mean p (meanDist u p))
        = p i * (z i * meanDist u p i) - z k * (p i * meanDist u p i)
          - mean p (meanDist u p) * (p i * z i) + z k * mean p (meanDist u p) * p i := fun i => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
    rw [cov_eq]
    simp only [mean]
    ring
  rw [e]
  refine Finset.sum_neg' (fun i _ => ?_) ⟨j0, Finset.mem_univ j0, ?_⟩
  · by_cases h : i = k
    · rw [h]; simp
    · exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hp i) (sub_neg.mpr (hz i h))) (sub_pos.mpr (hv i h))).le
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hp j0) (sub_neg.mpr (hz j0 hj0))) (sub_pos.mpr (hv j0 hj0))

/-- Theorem 11, second part: once the leader's weight passes the threshold, diversity falls on the whole path. -/
theorem selection_lowers_diversity [DecidableEq ι] {u : ι → ι → ℝ} {p z : ι → ℝ} {k : ι} {a b : ℝ}
    (hdiag : ∀ i, u i i = 0) (hsymm : ∀ i j, u i j = u j i) (hult : ∀ i j l, u i j ≤ max (u i l) (u l j))
    (ha : 0 < a) (hlo : ∀ j, j ≠ k → a ≤ u k j) (hhi : ∀ j, j ≠ k → u k j ≤ b)
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hz : ∀ j, j ≠ k → z j < z k) (hne : ∃ j, j ≠ k)
    (hthr : b * (1 - p k ^ 2) ≤ a * p k) :
    StrictAntiOn (fun s => diversity u (tilt p z s)) (Set.Icc 0 1) := by
  have hder : ∀ s, HasDerivAt (fun t => diversity u (tilt p z t))
      (2 * cov (tilt p z s) z (meanDist u (tilt p z s))) s :=
    fun s => hasDerivAt_diversity hsymm fun i => hasDerivAt_tilt hp z s i
  have hbpos : 0 < b := by
    obtain ⟨j0, hj0⟩ := hne
    exact ha.trans_le ((hlo j0 hj0).trans (hhi j0 hj0))
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (fun s _ => (hder s).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [interior_Icc] at hs
  rw [(hder s).deriv]
  have hz' : ∀ j, z j ≤ z k := fun j => by
    by_cases h : j = k
    · rw [h]
    · exact (hz j h).le
  have hw := leader_weight_mono hp h1 hz' hs.1.le
  have hthr' : b * (1 - tilt p z s k ^ 2) ≤ a * tilt p z s k := by
    have h2 : p k ^ 2 ≤ tilt p z s k ^ 2 := pow_le_pow_left₀ (hp k).le hw 2
    calc b * (1 - tilt p z s k ^ 2) ≤ b * (1 - p k ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hbpos.le
      _ ≤ a * p k := hthr
      _ ≤ a * tilt p z s k := mul_le_mul_of_nonneg_left hw ha.le
  have := cov_neg_of_leader hdiag hsymm hult ha hlo hhi (tilt_pos hp z s) (tilt_sum hp z s) hz hne hthr'
  linarith

/-- Theorem 11, first part: the change in diversity is twice the integral of the covariance along the path. -/
theorem selection_identity {u : ι → ι → ℝ} {p : ι → ℝ} (z : ι → ℝ) (hsymm : ∀ i j, u i j = u j i) (hp : ∀ i, 0 < p i)
    (h1 : ∑ i, p i = 1) :
    diversity u (tilt p z 1) - diversity u p = 2 * ∫ s in (0:ℝ)..1, cov (tilt p z s) z (meanDist u (tilt p z s)) := by
  have hc : ∀ i, Continuous fun s => tilt p z s i := fun i =>
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_tilt hp z s i).continuousAt
  have hcov : Continuous fun s => 2 * cov (tilt p z s) z (meanDist u (tilt p z s)) := by
    unfold cov meanDist mean
    refine continuous_const.mul (continuous_finset_sum _ fun i _ => ((hc i).mul (continuous_const.sub
      (continuous_finset_sum _ fun j _ => (hc j).mul continuous_const))).mul
      (continuous_finset_sum _ fun j _ => (hc j).mul continuous_const))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun s => diversity u (tilt p z s)) (f' := fun s => 2 * cov (tilt p z s) z (meanDist u (tilt p z s)))
    (fun s _ => hasDerivAt_diversity hsymm fun i => hasDerivAt_tilt hp z s i) (hcov.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h
  rw [h]
  show _ = diversity u (tilt p z 1) - diversity u (tilt p z 0)
  rw [tilt_zero h1]

omit [Fintype ι] [Nonempty ι] in
/-- The threshold as printed in the paper, with `κ = b / a`. -/
theorem threshold_form {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : (√(1 + 4 * (b / a) ^ 2) - 1) / (2 * (b / a)) ≤ x) : b * (1 - x ^ 2) ≤ a * x := by
  set κ := b / a with hκ
  have hk : 0 < κ := div_pos hb ha
  have hba : b = κ * a := by rw [hκ]; field_simp
  have hr : √(1 + 4 * κ ^ 2) ≤ 2 * κ * x + 1 := by
    rw [div_le_iff₀ (by positivity)] at hx; linarith
  have h2 : 1 + 4 * κ ^ 2 ≤ (2 * κ * x + 1) ^ 2 := by
    have h0 : 0 ≤ √(1 + 4 * κ ^ 2) := Real.sqrt_nonneg _
    have hs : √(1 + 4 * κ ^ 2) ^ 2 = 1 + 4 * κ ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  have h3 : κ * (κ * (1 - x ^ 2)) ≤ κ * x := by nlinarith
  have h4 : κ * (1 - x ^ 2) ≤ x := le_of_mul_le_mul_left h3 hk
  rw [hba]
  nlinarith

end Landscapes
