import Landscapes.Concentration
import Landscapes.Barriers
import Landscapes.Dynamics
import Landscapes.Scale

/-! Points raised by the eighth review: a gap that varies in time, scales beyond the dictionary, the meaning of
"accessible", the linear event bound, the path graph of Section 3, and a data law that follows the models in use. -/

open Finset MeasureTheory ProbabilityTheory

namespace Landscapes

section Gaps
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {Z : ℕ → Ω → ℝ} {B : ℝ} {g : ℕ → ℝ}

/-- The hypotheses of Theorem 1 with a gap that depends on time and may be negative. -/
structure HasGaps (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (B : ℝ) (g : ℕ → ℝ) : Prop where
  adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Z t)
  bounded : ∀ t, ∀ᵐ ω ∂μ, |Z t ω| ≤ B
  gap : ∀ t, ∀ᵐ ω ∂μ, g t ≤ (μ[Z t|ℱ t]) ω

omit [IsProbabilityMeasure μ] in
theorem HasGaps.sum_measurable (h : HasGaps ℱ μ Z B g) (n : ℕ) : StronglyMeasurable[ℱ n] fun ω => ∑ t ∈ Finset.range n, Z t ω :=
  Finset.stronglyMeasurable_fun_sum _ fun t ht => (h.adapted t).mono (ℱ.mono (Finset.mem_range.mp ht))

theorem HasGaps.exp_integrable (h : HasGaps ℱ μ Z B g) {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    Integrable (fun ω => Real.exp (-(v * ∑ t ∈ Finset.range n, Z t ω))) μ := by
  refine Integrable.of_bound ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).comp_aestronglyMeasurable
    ((h.sum_measurable n).mono (ℱ.le n)).aestronglyMeasurable) (Real.exp (v * (n * B))) ?_
  filter_upwards [ae_all_iff.mpr h.bounded] with ω hω
  have hs : |∑ t ∈ Finset.range n, Z t ω| ≤ n * B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => hω t).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hs).1])

theorem HasGaps.exp_bound (h : HasGaps ℱ μ Z B g) (hB : 0 < B) (hg0 : ∀ t, -B ≤ g t) (hg1 : ∀ t, g t ≤ B) {v : ℝ}
    (hv : 0 ≤ v) (n : ℕ) : ∫ ω, Real.exp (-(v * ∑ t ∈ Finset.range n, Z t ω)) ∂μ
      ≤ Real.exp (-(v * ∑ t ∈ Finset.range n, g t) + n * (v ^ 2 * B ^ 2 / 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set W : Ω → ℝ := fun ω => Real.exp (-(v * ∑ t ∈ Finset.range n, Z t ω)) with hW
    set E : Ω → ℝ := fun ω => Real.exp (-(v * Z n ω)) with hE
    set C := Real.exp (-(v * g n) + v ^ 2 * B ^ 2 / 2) with hC
    have hsplit : (fun ω => Real.exp (-(v * ∑ t ∈ Finset.range (n + 1), Z t ω))) = W * E := by
      funext ω
      rw [Pi.mul_apply, hW, hE, ← Real.exp_add, Finset.sum_range_succ]; ring_nf
    have hWE : Integrable (W * E) μ := by rw [← hsplit]; exact h.exp_integrable hv (n + 1)
    have hZm : AEStronglyMeasurable (Z n) μ := ((h.adapted n).mono (ℱ.le (n + 1))).aestronglyMeasurable
    have hEi : Integrable E μ := by
      refine Integrable.of_bound ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).comp_aestronglyMeasurable hZm)
        (Real.exp (v * B)) ?_
      filter_upwards [h.bounded n] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hω).1])
    have hWm : StronglyMeasurable[ℱ n] W :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).comp_stronglyMeasurable (h.sum_measurable n)
    have hpull := condExp_mul_of_stronglyMeasurable_left hWm hWE hEi
    have hstep := cond_step (ℱ.le n) hZm hB (h.bounded n) (hg0 n) (hg1 n) (h.gap n) hv
    rw [hsplit, ← integral_condExp (ℱ.le n), integral_congr_ae hpull]
    calc ∫ ω, (W * μ[E|ℱ n]) ω ∂μ ≤ ∫ ω, W ω * C ∂μ := by
          refine integral_mono_ae (integrable_condExp.congr hpull) ((h.exp_integrable hv n).mul_const C) ?_
          filter_upwards [hstep] with ω hω
          exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
      _ = (∫ ω, W ω ∂μ) * C := integral_mul_const _ _
      _ ≤ Real.exp (-(v * ∑ t ∈ Finset.range n, g t) + n * (v ^ 2 * B ^ 2 / 2)) * C :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = _ := by
          rw [hC, ← Real.exp_add, Finset.sum_range_succ]
          congr 1; push_cast; ring

/-- Tail bound: only the sum of the gaps matters. -/
theorem HasGaps.tail (h : HasGaps ℱ μ Z B g) (hB : 0 < B) (hg0 : ∀ t, -B ≤ g t) (hg1 : ∀ t, g t ≤ B) {n : ℕ} (hn : 0 < n)
    {z : ℝ} (hz : 0 ≤ z) :
    μ.real {ω | ∑ t ∈ Finset.range n, Z t ω ≤ ∑ t ∈ Finset.range n, g t - z} ≤ Real.exp (-(z ^ 2 / (2 * n * B ^ 2))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set v := z / (n * B ^ 2) with hv
  have hv0 : 0 ≤ v := by positivity
  have h1 := measure_le_le_exp_mul_mgf (μ := μ) (X := fun ω => ∑ t ∈ Finset.range n, Z t ω) (t := -v)
    (∑ t ∈ Finset.range n, g t - z) (by linarith) (by simpa only [neg_mul] using h.exp_integrable hv0 n)
  refine h1.trans ?_
  have h2 := h.exp_bound hB hg0 hg1 hv0 n
  unfold mgf
  simp only [neg_mul, neg_neg]
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]
  congr 1
  rw [hv]; field_simp; ring

/-- Theorem 1 with gaps that vary in time: `n g` is replaced by the sum of the gaps. -/
theorem selection_varying_gap {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ → Ω → ι → ℝ} (hp : ∀ t ω k, 0 < p t ω k)
    {π₀ : ι → ℝ} (h0 : ∀ k, 0 < π₀ k) (h1 : ∑ k, π₀ k = 1) {s : ι} (hK : 2 ≤ Fintype.card ι) (hB : 0 < B)
    (hg0 : ∀ t, -B ≤ g t) (hg1 : ∀ t, g t ≤ B)
    (h : ∀ k, k ≠ s → HasGaps ℱ μ (fun t ω => Real.log (p t ω s / p t ω k)) B g) {n : ℕ} (hn : 0 < n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ μ.real {ω | (1 + (1 - π₀ s) / π₀ s * Real.exp (-(∑ t ∈ Finset.range n, g t
      - B * √(2 * n * Real.log ((Fintype.card ι - 1) / α)))))⁻¹ ≤ posterior π₀ (fun t => p t ω) n s} := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hK' : (1:ℝ) ≤ Fintype.card ι - 1 := by
    have : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hK
    linarith
  set q := (Fintype.card ι - 1 : ℝ) / α with hq
  have hq1 : 1 ≤ q := by rw [hq, le_div_iff₀ hα0]; linarith
  have hlog : 0 ≤ Real.log q := Real.log_nonneg hq1
  set z := B * √(2 * n * Real.log q) with hz
  have hz0 : 0 ≤ z := mul_nonneg hB.le (Real.sqrt_nonneg _)
  have hz2 : z ^ 2 / (2 * n * B ^ 2) = Real.log q := by
    rw [hz, mul_pow, Real.sq_sqrt (by positivity)]; field_simp
  set G := ∑ t ∈ Finset.range n, g t
  set good := {ω | (1 + (1 - π₀ s) / π₀ s * Real.exp (-(G - z)))⁻¹ ≤ posterior π₀ (fun t => p t ω) n s}
  let bad : ι → Set Ω := fun k => {ω | ∑ t ∈ Finset.range n, Real.log (p t ω s / p t ω k) ≤ G - z}
  have hbad : μ.real (⋃ k ∈ Finset.univ.erase s, bad k) ≤ α := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k hk => (h k (Finset.ne_of_mem_erase hk)).tail hB hg0 hg1 hn hz0).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨s⟩), Nat.cast_one, hz2, Real.exp_neg, Real.exp_log (by linarith), hq]
    have : (Fintype.card ι - 1 : ℝ) ≠ 0 := by linarith
    field_simp
  have hcover : (Set.univ : Set Ω) ⊆ good ∪ ⋃ k ∈ Finset.univ.erase s, bad k := by
    intro ω _
    by_cases hω : ω ∈ ⋃ k ∈ Finset.univ.erase s, bad k
    · exact Or.inr hω
    · refine Or.inl (posterior_lower h0 h1 (fun t k => hp t ω k) n s fun k hk => ?_)
      by_contra hc
      refine hω ?_
      simp only [Set.mem_iUnion]
      exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, (not_le.mp hc).le⟩
  have h3 := measureReal_mono (μ := μ) hcover
  rw [measureReal_univ_eq_one] at h3
  have h4 := measureReal_union_le (μ := μ) good (⋃ k ∈ Finset.univ.erase s, bad k)
  linarith

/-- The bound improves on the prior weight only for `n > 2 B² log((K-1)/α) / g²`. -/
theorem informative_from {B g l n : ℝ} (hB : 0 < B) (hg : 0 < g) (hl : 0 ≤ l) (hn : 0 < n) :
    0 < n * g - B * √(2 * n * l) ↔ 2 * B ^ 2 * l / g ^ 2 < n := by
  have h0 : B * √(2 * n * l) = √(B ^ 2 * (2 * n * l)) := by rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB.le]
  rw [sub_pos, h0, Real.sqrt_lt' (mul_pos hn hg), div_lt_iff₀ (by positivity)]
  constructor <;> intro h
  · have : n * (2 * B ^ 2 * l) < n * (n * g ^ 2) := by nlinarith
    exact lt_of_mul_lt_mul_left this hn.le
  · nlinarith [mul_lt_mul_of_pos_left h hn]

end Gaps

section Scales
variable {ι : Type*} [Fintype ι]

/-- Beyond the dictionary diameter every model is connected and the integrand of diversity is zero. A review says that
it equals the Simpson index there. -/
theorem no_diversity_beyond_diameter {u : ι → ι → ℝ} {p : ι → ℝ} {r : ℝ} (h : ∀ i j, u i j ≤ r) :
    ∑ i, ∑ j, p i * p j * (if r < u i j then (1:ℝ) else 0) = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [if_neg (not_lt.mpr (h i j)), mul_zero]

/-- The Simpson index is the value below the smallest distance. -/
theorem simpson_below_smallest [DecidableEq ι] {u : ι → ι → ℝ} {p : ι → ℝ} (h1 : ∑ i, p i = 1) {r : ℝ} (hr : 0 ≤ r)
    (hd : ∀ i, u i i = 0) (h : ∀ i j, i ≠ j → r < u i j) :
    ∑ i, ∑ j, p i * p j * (if r < u i j then (1:ℝ) else 0) = 1 - ∑ i, p i ^ 2 := by
  have hterm : ∀ i j, p i * p j * (if r < u i j then (1:ℝ) else 0) = p i * p j - if i = j then p i ^ 2 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [hd, if_neg (not_lt.mpr hr), if_pos rfl]; ring
    · rw [if_pos (h i j hij), if_neg hij]; ring
  simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end Scales

/-- A review calls `j` accessible from `i` when a path joins them through models of value at most `f i`. From a strict
local minimum no such path leaves `i`, so that reading would make every bar essential. -/
theorem no_path_below_local_min {ι : Type*} {adj : ι → ι → Prop} {f : ι → ℝ} {i : ι} (hmin : ∀ j, adj i j → j ≠ i → f i < f j)
    {j : ι} (h : Reach adj f (f i) i j) : j = i := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    rw [ih] at hs
    by_contra hne
    exact absurd hs.2 (not_le.mpr (hmin _ hs.1 hne))

/-- `|P(A) - S(A)|² ≤ h²(2 - h²)`, so the linear bound `√2 h` is never attained for `h > 0`. -/
theorem linear_bound_not_attained {κ : Type*} [Fintype κ] [DecidableEq κ] {P S : κ → ℝ} (hP : IsLaw P) (hS : IsLaw S)
    (A : Finset κ) (h : 0 < hell P S) : ∑ x ∈ A, P x - ∑ x ∈ A, S x < √2 * hell P S := by
  let ε : κ → ℝ := fun i => if i ∈ A then 1 else -1
  have hε : ∀ i, ε i ^ 2 = 1 := fun i => by by_cases h : i ∈ A <;> simp [ε, h]
  have h0 : ∑ i, (P i - S i) = 0 := by rw [Finset.sum_sub_distrib, hP.sum_one, hS.sum_one, sub_self]
  have key : ∑ i, (ε i * (√(P i) - √(S i))) * (√(P i) + √(S i)) = 2 * (∑ i ∈ A, P i - ∑ i ∈ A, S i) := by
    have h1 : ∀ i, (ε i * (√(P i) - √(S i))) * (√(P i) + √(S i))
        = 2 * (if i ∈ A then P i - S i else 0) - (P i - S i) := fun i => by
      have : (√(P i) - √(S i)) * (√(P i) + √(S i)) = P i - S i := by
        have a := Real.mul_self_sqrt (hP.nonneg i)
        have b := Real.mul_self_sqrt (hS.nonneg i)
        linear_combination a - b
      rw [mul_assoc, this]
      by_cases h : i ∈ A
      · simp only [ε, h, if_true]; ring
      · simp only [ε, h, if_false]; ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum] at *
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_sub_distrib]
    linarith
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ε i * (√(P i) - √(S i))) (fun i => √(P i) + √(S i))
  rw [key] at cs
  have h2 : ∑ i, (ε i * (√(P i) - √(S i))) ^ 2 = 2 * hellSq P S := by
    simp only [mul_pow, hε, one_mul]; exact sum_sub_sq hP hS
  rw [h2, sum_add_sq hP hS] at cs
  have hsq := hell_sq hP hS
  have hpos : 0 < hellSq P S := by rw [← hsq]; positivity
  have haff : affinity P S = 1 - hellSq P S := by unfold hellSq; ring
  rw [haff] at cs
  have h3 : (∑ x ∈ A, P x - ∑ x ∈ A, S x) ^ 2 < (√2 * hell P S) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), hsq]; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h3

/-- The graph of the example in Section 3 at `δ = .4`: models 1 and 2, and 2 and 3, are joined, and 1 and 3 are not. -/
theorem example_path :
    hellSq (![0.64, 0.35, 0.01] : Fin 3 → ℝ) ![0.49, 0.255, 0.255] ≤ 0.4 ^ 2 ∧
    hellSq (![0.49, 0.255, 0.255] : Fin 3 → ℝ) ![0.64, 0.01, 0.35] ≤ 0.4 ^ 2 ∧
    0.4 ^ 2 < hellSq (![0.64, 0.35, 0.01] : Fin 3 → ℝ) ![0.64, 0.01, 0.35] := by
  have aff3 : ∀ a b c d e f : ℝ, affinity (![a, b, c] : Fin 3 → ℝ) ![d, e, f] = √(a * d) + √(b * e) + √(c * f) := by
    intro a b c d e f; unfold affinity; rw [Fin.sum_univ_three]; rfl
  have r1 : (0.56:ℝ) ≤ √(0.64 * 0.49) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have r2 : (0.298:ℝ) ≤ √(0.35 * 0.255) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have r1' : (0.56:ℝ) ≤ √(0.49 * 0.64) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have r2' : (0.298:ℝ) ≤ √(0.255 * 0.35) := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have r3 : √((0.64:ℝ) * 0.64) ≤ 0.64 := by rw [Real.sqrt_mul_self (by norm_num)]
  have r4 : √((0.35:ℝ) * 0.01) ≤ 0.06 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have r5 : √((0.01:ℝ) * 0.35) ≤ 0.06 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩ <;> unfold hellSq <;> rw [aff3]
  · have := Real.sqrt_nonneg ((0.01:ℝ) * 0.255); norm_num at *; linarith
  · have := Real.sqrt_nonneg ((0.255:ℝ) * 0.01); norm_num at *; linarith
  · norm_num at *; linarith

/-- When the data law moves towards the mixture of the models in use, the even split is stable if `c β < κ` and
unstable if `c β > κ`. -/
theorem herding_stability {κ l c β : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1) (hκl : κ + l < 2)
    (hc : 0 < c) (hβ : 0 < β) :
    let f := feedbackMap κ l c fun h => 1 / 2 - -β * Real.tanh (h / 2)
    (c * β < κ → LocallyStable f (0, 1 / 2)) ∧ (κ < c * β → LocallyUnstable f (0, 1 / 2)) := by
  intro f
  have h0 : (fun h : ℝ => 1 / 2 - -β * Real.tanh (h / 2)) 0 = 1 / 2 := by simp
  constructor
  · intro h
    refine general_stable hκ hκ1 hl hl1 hc h0 (response_deriv (-β)) ?_ ?_
    · rw [div_lt_iff₀ (by positivity)]; nlinarith
    · rw [lt_div_iff₀ (by positivity)]
      nlinarith [mul_pos hc (mul_pos hl hβ), mul_nonneg hκ.le (sub_nonneg.mpr hl1)]
  · intro h
    refine general_unstable_below hl hc hκl h0 (response_deriv (-β)) ?_
    rw [lt_div_iff₀ (by positivity)]; nlinarith

/-- The mixture with weights `w` and `1 - w` gives the target `1/2 + β tanh(h/2)`. -/
theorem mixture_target (a h : ℝ) : (1 / (1 + Real.exp (-h))) * (1 - a) + (1 - 1 / (1 + Real.exp (-h))) * a
    = 1 / 2 - -(1 / 2 - a) * Real.tanh (h / 2) := by
  have hx := Real.exp_pos (h / 2)
  have e1 : Real.exp (-h) = (Real.exp (h / 2) * Real.exp (h / 2))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]; congr 1; ring
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg (h / 2), e1]
  set x := Real.exp (h / 2)
  have h1 : x * x + 1 ≠ 0 := by positivity
  field_simp
  ring

end Landscapes
