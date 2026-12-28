import Landscapes.Basic

/-! Hellinger distance on finite laws: Section 2.2 and the inequalities behind Theorem 2 and Corollary 3. -/

open Finset

namespace Landscapes

variable {ι : Type*} [Fintype ι]

theorem sum_sub_sq {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    ∑ i, (√(p i) - √(q i)) ^ 2 = 2 * hellSq p q := by
  have h : ∀ i, (√(p i) - √(q i)) ^ 2 = p i + q i - 2 * √(p i * q i) := fun i => by
    rw [Real.sqrt_mul (hp.nonneg i), sub_sq, Real.sq_sqrt (hp.nonneg i), Real.sq_sqrt (hq.nonneg i)]; ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_one, hq.sum_one]
  unfold hellSq affinity; ring

theorem sum_add_sq {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    ∑ i, (√(p i) + √(q i)) ^ 2 = 2 * (1 + affinity p q) := by
  have h : ∀ i, (√(p i) + √(q i)) ^ 2 = p i + q i + 2 * √(p i * q i) := fun i => by
    rw [Real.sqrt_mul (hp.nonneg i), add_sq, Real.sq_sqrt (hp.nonneg i), Real.sq_sqrt (hq.nonneg i)]; ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, hp.sum_one, hq.sum_one]
  unfold affinity; ring

theorem hellSq_nonneg {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) : 0 ≤ hellSq p q := by
  have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (√(p i) - √(q i))
  rw [sum_sub_sq hp hq] at this; linarith

theorem affinity_nonneg (p q : ι → ℝ) : 0 ≤ affinity p q := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem hellSq_le_one (p q : ι → ℝ) : hellSq p q ≤ 1 := by
  have := affinity_nonneg p q; unfold hellSq; linarith

theorem hell_nonneg (p q : ι → ℝ) : 0 ≤ hell p q := Real.sqrt_nonneg _

theorem hell_le_one (p q : ι → ℝ) : hell p q ≤ 1 := by
  unfold hell; rw [Real.sqrt_le_one_iff]; exact hellSq_le_one p q

theorem hell_sq {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) : hell p q ^ 2 = hellSq p q :=
  Real.sq_sqrt (hellSq_nonneg hp hq)

theorem hell_symm (p q : ι → ℝ) : hell p q = hell q p := by
  unfold hell hellSq affinity; simp only [mul_comm]

/-- The square-root embedding into Euclidean space. -/
noncomputable def emb (p : ι → ℝ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => √(p i) / √2

theorem hell_eq_dist {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) : hell p q = dist (emb p) (emb q) := by
  rw [EuclideanSpace.dist_eq]
  unfold hell
  congr 1
  have h : ∀ i, dist ((emb p) i) ((emb q) i) ^ 2 = (√(p i) - √(q i)) ^ 2 / 2 := fun i => by
    rw [Real.dist_eq, sq_abs]
    show (√(p i) / √2 - √(q i) / √2) ^ 2 = _
    rw [← sub_div, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp only [h, ← Finset.sum_div, sum_sub_sq hp hq]
  ring

/-- Hellinger distance satisfies the triangle inequality. -/
theorem hell_triangle {p q r : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) (hr : IsLaw r) :
    hell p r ≤ hell p q + hell q r := by
  rw [hell_eq_dist hp hr, hell_eq_dist hp hq, hell_eq_dist hq hr]; exact dist_triangle _ _ _

/-- Reverse triangle inequality, the first step of Theorem 2. -/
theorem abs_hell_sub_le {p q m : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) (hm : IsLaw m) :
    |hell p m - hell q m| ≤ hell p q := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [hell_triangle hp hq hm]
  · have := hell_triangle hq hp hm
    rw [hell_symm q p] at this; linarith

/-- Total variation bound for one event: `|P(A) - Q(A)| ≤ √2 d_H(P, Q)`, in squared form. -/
theorem event_sq_le {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) [DecidableEq ι] (A : Finset ι) :
    (∑ i ∈ A, p i - ∑ i ∈ A, q i) ^ 2 ≤ 2 * hellSq p q := by
  let ε : ι → ℝ := fun i => if i ∈ A then 1 else -1
  have hε : ∀ i, ε i ^ 2 = 1 := fun i => by by_cases h : i ∈ A <;> simp [ε, h]
  have h0 : ∑ i, (p i - q i) = 0 := by rw [Finset.sum_sub_distrib, hp.sum_one, hq.sum_one, sub_self]
  have key : ∑ i, (ε i * (√(p i) - √(q i))) * (√(p i) + √(q i)) = 2 * (∑ i ∈ A, p i - ∑ i ∈ A, q i) := by
    have h1 : ∀ i, (ε i * (√(p i) - √(q i))) * (√(p i) + √(q i))
        = 2 * (if i ∈ A then p i - q i else 0) - (p i - q i) := fun i => by
      have : (√(p i) - √(q i)) * (√(p i) + √(q i)) = p i - q i := by
        have a := Real.mul_self_sqrt (hp.nonneg i)
        have b := Real.mul_self_sqrt (hq.nonneg i)
        linear_combination a - b
      rw [mul_assoc, this]
      by_cases h : i ∈ A
      · simp only [ε, h, if_true]; ring
      · simp only [ε, h, if_false]; ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum] at *
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib]
    linarith
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ε i * (√(p i) - √(q i))) (fun i => √(p i) + √(q i))
  rw [key] at cs
  have h2 : ∑ i, (ε i * (√(p i) - √(q i))) ^ 2 = 2 * hellSq p q := by
    simp only [mul_pow, hε, one_mul]; exact sum_sub_sq hp hq
  rw [h2, sum_add_sq hp hq] at cs
  have ha : affinity p q ≤ 1 := by have := hellSq_nonneg hp hq; unfold hellSq at this; linarith
  have hn := hellSq_nonneg hp hq
  nlinarith

/-- Finite KL divergence. -/
noncomputable def kl (p q : ι → ℝ) : ℝ := ∑ i, p i * Real.log (p i / q i)

/-- `1 - d_H² ≥ exp(-KL / 2)`, the KL bound in Theorem 2, for laws with positive probabilities. -/
theorem exp_neg_kl_le_affinity {p q : ι → ℝ} (hp : IsLaw p) (hpp : ∀ i, 0 < p i) (hqp : ∀ i, 0 < q i) :
    Real.exp (-(kl p q) / 2) ≤ affinity p q := by
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := p)
    (p := fun i => -(Real.log (p i / q i)) / 2) (fun i _ => hp.nonneg i) hp.sum_one (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have e1 : ∑ i, p i * (-(Real.log (p i / q i)) / 2) = -(kl p q) / 2 := by
    unfold kl
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, p i * Real.exp (-(Real.log (p i / q i)) / 2) = affinity p q := by
    unfold affinity
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr : 0 < q i / p i := div_pos (hqp i) (hpp i)
    have : Real.exp (-(Real.log (p i / q i)) / 2) = √(q i / p i) := by
      rw [← Real.log_inv, inv_div, Real.exp_half, Real.exp_log hr]
    rw [this]
    calc p i * √(q i / p i) = √(p i ^ 2 * (q i / p i)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hpp i).le]
      _ = √(p i * q i) := by congr 1; have := (hpp i).ne'; field_simp
  rw [e1, e2] at h
  exact h

theorem hellSq_le_kl {p q : ι → ℝ} (hp : IsLaw p) (hpp : ∀ i, 0 < p i) (hqp : ∀ i, 0 < q i) :
    hellSq p q ≤ 1 - Real.exp (-(kl p q) / 2) ∧ 1 - Real.exp (-(kl p q) / 2) ≤ kl p q / 2 := by
  constructor
  · have := exp_neg_kl_le_affinity hp hpp hqp; unfold hellSq; linarith
  · have := Real.add_one_le_exp (-(kl p q) / 2); linarith

/-- Squared Hellinger distance is convex in its first argument. -/
theorem hellSq_mix {p q r : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) (hr : IsLaw r) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    hellSq (fun i => (1 - l) * p i + l * q i) r ≤ (1 - l) * hellSq p r + l * hellSq q r := by
  have h : (1 - l) * affinity p r + l * affinity q r ≤ affinity (fun i => (1 - l) * p i + l * q i) r := by
    unfold affinity
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have ha := mul_nonneg (hp.nonneg i) (hr.nonneg i)
    have hb := mul_nonneg (hq.nonneg i) (hr.nonneg i)
    apply Real.le_sqrt_of_sq_le
    have e : ((1 - l) * p i + l * q i) * r i = (1 - l) * √(p i * r i) ^ 2 + l * √(q i * r i) ^ 2 := by
      rw [Real.sq_sqrt ha, Real.sq_sqrt hb]; ring
    rw [e]
    nlinarith [mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (√(p i * r i) - √(q i * r i)))]
  unfold hellSq; linarith

theorem mix_isLaw {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    IsLaw (fun i => (1 - l) * p i + l * q i) where
  nonneg i := add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (hp.nonneg i)) (mul_nonneg h0 (hq.nonneg i))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.sum_one, hq.sum_one]; ring

/-- Corollary 3: a drift step with rate `l` moves the law by at most `√l` times the distance to the target. -/
theorem drift_step {p f : ι → ℝ} (hp : IsLaw p) (hf : IsLaw f) {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) :
    hell (fun i => (1 - l) * p i + l * f i) p ≤ √l * hell f p := by
  have h := hellSq_mix hp hf hp h0 h1
  have hpp : hellSq p p = 0 := by
    unfold hellSq affinity
    simp only [Real.sqrt_mul_self (hp.nonneg _), hp.sum_one, sub_self]
  rw [hpp, mul_zero, zero_add] at h
  unfold hell
  rw [← Real.sqrt_mul h0]
  exact Real.sqrt_le_sqrt h

end Landscapes
