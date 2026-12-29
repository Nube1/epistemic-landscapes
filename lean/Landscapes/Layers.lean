import Landscapes.Scale

/-! The integral form of diversity (Theorem 8) and its concavity (Theorem 13). -/

open Finset MeasureTheory

namespace Landscapes

variable {ι : Type*} [Fintype ι]

theorem layer_eq (c : ℝ) : (fun r : ℝ => if r < c then (1:ℝ) else 0) = (Set.Iio c).indicator fun _ => 1 := by
  funext r; simp [Set.indicator, Set.mem_Iio]

theorem layer_integrable (c : ℝ) : IntervalIntegrable (fun r : ℝ => if r < c then (1:ℝ) else 0) volume 0 1 := by
  rw [layer_eq, intervalIntegrable_iff]
  exact (integrableOn_const (by simp)).indicator measurableSet_Iio

theorem layer {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : ∫ r in (0:ℝ)..1, (if r < c then (1:ℝ) else 0) = c := by
  rw [layer_eq, intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  have : Set.Iio c ∩ Set.Ioc 0 1 = Set.Ioo 0 c := by
    ext r; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans h1⟩⟩
  rw [this]
  simp [h0]

/-- `∑ᵢⱼ xᵢ yⱼ uᵢⱼ` as an integral over scales. -/
theorem bilinear_layers {u : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ u i j) (h1 : ∀ i j, u i j ≤ 1) (x y : ι → ℝ) :
    ∑ i, ∑ j, x i * y j * u i j = ∫ r in (0:ℝ)..1, ∑ i, ∑ j, x i * y j * (if r < u i j then 1 else 0) := by
  have hint : ∀ i ∈ (Finset.univ : Finset ι), IntervalIntegrable
      (fun r : ℝ => ∑ j, x i * y j * (if r < u i j then (1:ℝ) else 0)) volume 0 1 := fun i _ => by
    have e : (fun r : ℝ => ∑ j, x i * y j * (if r < u i j then (1:ℝ) else 0))
        = ∑ j, fun r : ℝ => x i * y j * (if r < u i j then (1:ℝ) else 0) := by
      funext r; rw [Finset.sum_apply]
    rw [e]
    exact IntervalIntegrable.sum _ fun j _ => (layer_integrable _).const_mul _
  rw [intervalIntegral.integral_finset_sum hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finset_sum fun j _ => (layer_integrable _).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, layer (h0 i j) (h1 i j)]

/-- Theorem 8, integral form: diversity is the integral over `r` of the probability that two draws are not joined. -/
theorem diversity_eq_integral {d u : ι → ι → ℝ} (hu : IsScale d u) (h1 : ∀ i j, u i j ≤ 1) (p : ι → ℝ) :
    diversity u p = ∫ r in (0:ℝ)..1, ∑ i, ∑ j, p i * p j * (if r < u i j then 1 else 0) ∧
    ∀ r, 0 ≤ r → ∀ i j, (r < u i j ↔ ¬ Joined d r i j) :=
  ⟨bilinear_layers hu.nonneg h1 p p, fun r hr i j => by rw [hu.iff i j r hr, not_le]⟩

/-- For an equivalence relation, `∑ xᵢ xⱼ` over related pairs is a sum of squares over the classes. -/
theorem classes_nonneg (s : Setoid ι) [DecidableRel s.r] (x : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * x j * (if s.r i j then 1 else 0) := by
  classical
  have h : ∑ i, ∑ j, x i * x j * (if s.r i j then (1:ℝ) else 0)
      = ∑ q : Quotient s, (∑ i with Quotient.mk s i = q, x i) * ∑ i with Quotient.mk s i = q, x i := by
    rw [← sum_push (Quotient.mk s) x fun q => ∑ i with Quotient.mk s i = q, x i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : s.r i j
    · rw [if_pos hij, if_pos (Quotient.sound (s.symm hij)), mul_one]
    · rw [if_neg hij, if_neg fun hq => hij (s.symm (Quotient.exact hq)), mul_zero, mul_zero]
  rw [h]
  exact Finset.sum_nonneg fun q _ => mul_self_nonneg _

/-- An ultrametric is conditionally negative definite: Corollary S6.11. -/
theorem ultrametric_neg_type {u : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ u i j) (h1 : ∀ i j, u i j ≤ 1) (hd : ∀ i, u i i = 0)
    (hs : ∀ i j, u i j = u j i) (hult : ∀ i j l, u i j ≤ max (u i l) (u l j)) {x : ι → ℝ} (hx : ∑ i, x i = 0) :
    ∑ i, ∑ j, x i * x j * u i j ≤ 0 := by
  classical
  rw [bilinear_layers h0 h1 x x]
  have h : ∀ r ∈ Set.Icc (0:ℝ) 1, ∑ i, ∑ j, x i * x j * (if r < u i j then (1:ℝ) else 0) ≤ 0 := by
    intro r hr
    let s : Setoid ι := ⟨fun i j => u i j ≤ r, fun i => by rw [hd]; exact hr.1, fun {i j} h => by rw [hs]; exact h,
      fun {i j k} h h' => (hult i k j).trans (max_le h h')⟩
    have hc := classes_nonneg s x
    have e : ∀ i j, x i * x j * (if r < u i j then (1:ℝ) else 0) = x i * x j - x i * x j * (if s.r i j then 1 else 0) := by
      intro i j
      by_cases hh : u i j ≤ r
      · rw [if_neg (not_lt.mpr hh), if_pos (show s.r i j from hh)]; ring
      · rw [if_pos (not_le.mp hh), if_neg (show ¬ s.r i j from hh)]; ring
    have e' : ∑ i, ∑ j, x i * x j * (if r < u i j then (1:ℝ) else 0)
        = (∑ i, x i) * (∑ j, x j) - ∑ i, ∑ j, x i * x j * (if s.r i j then 1 else 0) := by
      simp only [e, Finset.sum_sub_distrib, Finset.sum_mul_sum]
    rw [e', hx]
    linarith
  have := intervalIntegral.integral_nonneg (μ := volume) (f := fun r => -∑ i, ∑ j, x i * x j * (if r < u i j then (1:ℝ) else 0))
    zero_le_one fun r hr => neg_nonneg.mpr (h r hr)
  rw [intervalIntegral.integral_neg] at this
  linarith

/-- The algebra of Theorem 13. -/
theorem concavity_identity (u : ι → ι → ℝ) (p q : ι → ℝ) (t : ℝ) :
    diversity u (fun i => t * p i + (1 - t) * q i) - t * diversity u p - (1 - t) * diversity u q
      = t * (1 - t) * -∑ i, ∑ j, (p i - q i) * (p j - q j) * u i j := by
  unfold diversity
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Theorem 13: diversity is concave in the weights. -/
theorem diversity_concave {d u : ι → ι → ℝ} (hu : IsScale d u) (hs : ∀ i j, d i j = d j i) (h1 : ∀ i j, u i j ≤ 1)
    {p q : ι → ℝ} (hpq : ∑ i, p i = ∑ i, q i) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * diversity u p + (1 - t) * diversity u q ≤ diversity u (fun i => t * p i + (1 - t) * q i) := by
  have h := ultrametric_neg_type hu.nonneg h1 hu.diag (hu.symm hs) hu.ultra (x := fun i => p i - q i)
    (by rw [Finset.sum_sub_distrib, hpq, sub_self])
  have e := concavity_identity u p q t
  nlinarith [mul_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) (neg_nonneg.mpr h)]

/-- Theorem 13, strict part: with distinct laws, different weights give a strictly larger mixture value. -/
theorem diversity_strictly_concave [DecidableEq ι] {d u : ι → ι → ℝ} (hu : IsScale d u) (hs : ∀ i j, d i j = d j i)
    (h1 : ∀ i j, u i j ≤ 1) {m : ℝ} (hm : 0 < m) (hsep : ∀ i j, i ≠ j → m ≤ u i j)
    {p q : ι → ℝ} (hpq : ∑ i, p i = ∑ i, q i) (hne : p ≠ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t * diversity u p + (1 - t) * diversity u q < diversity u (fun i => t * p i + (1 - t) * q i) := by
  let v : ι → ι → ℝ := fun i j => if i = j then 0 else u i j - m
  have hv0 : ∀ i j, 0 ≤ v i j := fun i j => by
    by_cases h : i = j
    · simp [v, h]
    · simp only [v, if_neg h]; linarith [hsep i j h]
  have hsum : ∑ i, (p i - q i) = 0 := by rw [Finset.sum_sub_distrib, hpq, sub_self]
  have hv := ultrametric_neg_type (u := v) hv0
    (fun i j => by
      by_cases h : i = j
      · simp [v, h]
      · simp only [v, if_neg h]; linarith [h1 i j])
    (fun i => by simp [v])
    (fun i j => by
      by_cases h : i = j
      · rw [h]
      · simp only [v, if_neg h, if_neg (Ne.symm h), hu.symm hs i j])
    (fun i j l => by
      by_cases h : i = j
      · simp only [v, if_pos h]; exact le_max_of_le_left (hv0 i l)
      · by_cases h2 : i = l
        · rw [← h2]; exact le_max_right _ _
        · by_cases h3 : l = j
          · rw [h3]; exact le_max_left _ _
          · simp only [v, if_neg h, if_neg h2, if_neg h3]
            rw [max_sub_sub_right]
            linarith [hu.ultra i j l]) (x := fun i => p i - q i) hsum
  have hsq : 0 < ∑ i, (p i - q i) ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, Finset.mem_univ i, pow_pos_of_ne (sub_ne_zero.mpr hi)⟩
  have e2 : ∑ i, ∑ j, (p i - q i) * (p j - q j) * u i j
      = ∑ i, ∑ j, (p i - q i) * (p j - q j) * v i j - m * ∑ i, (p i - q i) ^ 2 := by
    have hterm : ∀ i j, (p i - q i) * (p j - q j) * u i j = (p i - q i) * (p j - q j) * v i j
        + m * ((p i - q i) * (p j - q j)) - (if i = j then m * (p i - q i) ^ 2 else 0) := by
      intro i j
      by_cases h : i = j
      · subst h; simp only [v, if_true, hu.diag]; ring
      · simp only [v, if_neg h]; ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, mul_zero, Finset.sum_const_zero]
    ring
  have e := concavity_identity u p q t
  have : 0 < -∑ i, ∑ j, (p i - q i) * (p j - q j) * u i j := by rw [e2]; nlinarith [mul_pos hm hsq]
  nlinarith [mul_pos (mul_pos ht0 (sub_pos.mpr ht1)) this]
where
  pow_pos_of_ne {x : ℝ} (h : x ≠ 0) : 0 < x ^ 2 := by positivity

end Landscapes
