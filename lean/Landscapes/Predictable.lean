import Landscapes.Concentration

/-! Theorem 1 in full: the gap at each date may be random, known at that date, and of either sign. -/

open MeasureTheory ProbabilityTheory Filter

namespace Landscapes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {Z : ℕ → Ω → ℝ} {B : ℝ}

/-- Each term minus its conditional mean. -/
noncomputable def centred (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (t : ℕ) (ω : Ω) : ℝ :=
  Z t ω - (μ[Z t|ℱ t]) ω

theorem centred_measurable (hZ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Z t)) (n : ℕ) :
    StronglyMeasurable[ℱ n] fun ω => ∑ t ∈ Finset.range n, centred ℱ μ Z t ω :=
  Finset.stronglyMeasurable_fun_sum _ fun t ht =>
    ((hZ t).mono (ℱ.mono (Finset.mem_range.mp ht))).sub
      (stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range.mp ht).le))

theorem centred_bounded (hB : 0 < B) (hb : ∀ t, ∀ᵐ ω ∂μ, |Z t ω| ≤ B) (n : ℕ) :
    ∀ᵐ ω ∂μ, |∑ t ∈ Finset.range n, centred ℱ μ Z t ω| ≤ n * (2 * B) := by
  filter_upwards [ae_all_iff.mpr hb, ae_all_iff.mpr fun t => cond_mean_bounded (m := ℱ t) hB (hb t)] with ω h1 h2
  have h : ∀ t, |centred ℱ μ Z t ω| ≤ 2 * B := fun t => by
    have a := abs_le.mp (h1 t)
    have b := abs_le.mp (h2 t)
    unfold centred
    rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => h t).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem centred_integrable (hZ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Z t)) (hB : 0 < B)
    (hb : ∀ t, ∀ᵐ ω ∂μ, |Z t ω| ≤ B) {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    Integrable (fun ω => Real.exp (-(v * ∑ t ∈ Finset.range n, centred ℱ μ Z t ω))) μ := by
  refine Integrable.of_bound ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).comp_aestronglyMeasurable
    ((centred_measurable hZ n).mono (ℱ.le n)).aestronglyMeasurable) (Real.exp (v * (n * (2 * B)))) ?_
  filter_upwards [centred_bounded (ℱ := ℱ) hB hb n] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hω).1])

theorem centred_exp_bound (hZ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Z t)) (hB : 0 < B)
    (hb : ∀ t, ∀ᵐ ω ∂μ, |Z t ω| ≤ B) {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    ∫ ω, Real.exp (-(v * ∑ t ∈ Finset.range n, centred ℱ μ Z t ω)) ∂μ ≤ Real.exp (v ^ 2 * B ^ 2 / 2) ^ n := by
  set C := Real.exp (v ^ 2 * B ^ 2 / 2) with hC
  induction n with
  | zero => simp
  | succ n ih =>
    set S : Ω → ℝ := fun ω => ∑ t ∈ Finset.range n, centred ℱ μ Z t ω with hS
    set m : Ω → ℝ := μ[Z n|ℱ n] with hm
    set W : Ω → ℝ := fun ω => Real.exp (-(v * S ω) + v * m ω) with hW
    set E : Ω → ℝ := fun ω => Real.exp (-(v * Z n ω)) with hE
    have hsplit : (fun ω => Real.exp (-(v * ∑ t ∈ Finset.range (n + 1), centred ℱ μ Z t ω))) = W * E := by
      funext ω
      rw [Pi.mul_apply, hW, hE, ← Real.exp_add, Finset.sum_range_succ]
      congr 1
      show -(v * (S ω + (Z n ω - m ω))) = -(v * S ω) + v * m ω + -(v * Z n ω)
      ring
    have hWE : Integrable (W * E) μ := by rw [← hsplit]; exact centred_integrable hZ hB hb hv (n + 1)
    have hZm : AEStronglyMeasurable (Z n) μ := ((hZ n).mono (ℱ.le (n + 1))).aestronglyMeasurable
    have hEi : Integrable E μ := by
      refine Integrable.of_bound ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).comp_aestronglyMeasurable hZm)
        (Real.exp (v * B)) ?_
      filter_upwards [hb n] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hω).1])
    have hWm : StronglyMeasurable[ℱ n] W :=
      Real.continuous_exp.comp_stronglyMeasurable
        (((centred_measurable hZ n).const_mul v).neg.add (stronglyMeasurable_condExp.const_mul v))
    have hpull := condExp_mul_of_stronglyMeasurable_left hWm hWE hEi
    have hstep := cond_step_centred (ℱ.le n) hZm hB (hb n) hv
    rw [hsplit, ← integral_condExp (ℱ.le n), integral_congr_ae hpull]
    calc ∫ ω, (W * μ[E|ℱ n]) ω ∂μ ≤ ∫ ω, Real.exp (-(v * S ω)) * C ∂μ := by
          refine integral_mono_ae (integrable_condExp.congr hpull) ((centred_integrable hZ hB hb hv n).mul_const C) ?_
          filter_upwards [hstep] with ω hω
          refine (mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le).trans (le_of_eq ?_)
          show Real.exp (-(v * S ω) + v * m ω) * Real.exp (-(v * m ω) + v ^ 2 * B ^ 2 / 2) = _
          rw [hC, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
      _ = (∫ ω, Real.exp (-(v * S ω)) ∂μ) * C := integral_mul_const _ _
      _ ≤ C ^ n * C := mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = C ^ (n + 1) := (pow_succ _ _).symm

theorem centred_tail (hZ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Z t)) (hB : 0 < B) (hb : ∀ t, ∀ᵐ ω ∂μ, |Z t ω| ≤ B)
    {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) :
    μ.real {ω | ∑ t ∈ Finset.range n, centred ℱ μ Z t ω ≤ -z} ≤ Real.exp (-(z ^ 2 / (2 * n * B ^ 2))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set v := z / (n * B ^ 2) with hv
  have hv0 : 0 ≤ v := by positivity
  have h1 := measure_le_le_exp_mul_mgf (μ := μ) (X := fun ω => ∑ t ∈ Finset.range n, centred ℱ μ Z t ω) (t := -v) (-z)
    (by linarith) (by simpa only [neg_mul] using centred_integrable hZ hB hb hv0 n)
  refine h1.trans ?_
  have h2 := centred_exp_bound hZ hB hb hv0 n
  unfold mgf
  simp only [neg_mul, neg_neg]
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  rw [hv]; field_simp; ring

/-- Theorem 1 with a gap `g t ω` that is known at time `t`, may be random and may be negative at some dates. -/
theorem selection_predictable_gap {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ → Ω → ι → ℝ} (hp : ∀ t ω k, 0 < p t ω k)
    {π₀ : ι → ℝ} (h0 : ∀ k, 0 < π₀ k) (h1 : ∑ k, π₀ k = 1) {s : ι} (hK : 2 ≤ Fintype.card ι) (hB : 0 < B)
    {g : ℕ → Ω → ℝ}
    (hZ : ∀ k, k ≠ s → ∀ t, StronglyMeasurable[ℱ (t + 1)] fun ω => Real.log (p t ω s / p t ω k))
    (hb : ∀ k, k ≠ s → ∀ t, ∀ᵐ ω ∂μ, |Real.log (p t ω s / p t ω k)| ≤ B)
    (hg : ∀ k, k ≠ s → ∀ t, ∀ᵐ ω ∂μ, g t ω ≤ (μ[fun ω => Real.log (p t ω s / p t ω k)|ℱ t]) ω)
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ μ.real {ω | (1 + (1 - π₀ s) / π₀ s * Real.exp (-(∑ t ∈ Finset.range n, g t ω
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
  let L : ι → ℕ → Ω → ℝ := fun k t ω => Real.log (p t ω s / p t ω k)
  set good := {ω | (1 + (1 - π₀ s) / π₀ s * Real.exp (-(∑ t ∈ Finset.range n, g t ω - z)))⁻¹ ≤ posterior π₀ (fun t => p t ω) n s}
  let bad : ι → Set Ω := fun k => {ω | ∑ t ∈ Finset.range n, centred ℱ μ (L k) t ω ≤ -z}
  have hbad : μ.real (⋃ k ∈ Finset.univ.erase s, bad k) ≤ α := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k hk => centred_tail (hZ k (Finset.ne_of_mem_erase hk)) hB
      (hb k (Finset.ne_of_mem_erase hk)) hn hz0).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨s⟩), Nat.cast_one, hz2, Real.exp_neg, Real.exp_log (by linarith), hq]
    have : (Fintype.card ι - 1 : ℝ) ≠ 0 := by linarith
    field_simp
  have hae : ∀ᵐ ω ∂μ, ∀ k, k ≠ s → ∀ t, g t ω ≤ (μ[L k t|ℱ t]) ω := by
    rw [ae_all_iff]; intro k
    by_cases hk : k = s
    · exact Eventually.of_forall fun ω h => absurd hk h
    · filter_upwards [ae_all_iff.mpr (hg k hk)] with ω hω _ using hω
  have hcover : ∀ᵐ ω ∂μ, ω ∈ (Set.univ : Set Ω) → ω ∈ good ∪ ⋃ k ∈ Finset.univ.erase s, bad k := by
    filter_upwards [hae] with ω hgω _
    by_cases hω : ω ∈ ⋃ k ∈ Finset.univ.erase s, bad k
    · exact Or.inr hω
    · refine Or.inl (posterior_lower h0 h1 (fun t k => hp t ω k) n s fun k hk => ?_)
      by_contra hc
      refine hω ?_
      simp only [Set.mem_iUnion]
      refine ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, ?_⟩
      show ∑ t ∈ Finset.range n, centred ℱ μ (L k) t ω ≤ -z
      have h3 : ∑ t ∈ Finset.range n, g t ω ≤ ∑ t ∈ Finset.range n, (μ[L k t|ℱ t]) ω :=
        Finset.sum_le_sum fun t _ => hgω k hk t
      have h4 := (not_le.mp hc).le
      unfold centred
      rw [Finset.sum_sub_distrib]
      have h5 : ∑ t ∈ Finset.range n, L k t ω ≤ ∑ t ∈ Finset.range n, g t ω - z := h4
      linarith
  have h3 : μ.real (Set.univ : Set Ω) ≤ μ.real (good ∪ ⋃ k ∈ Finset.univ.erase s, bad k) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hcover)
  rw [measureReal_univ_eq_one] at h3
  have h4 := measureReal_union_le (μ := μ) good (⋃ k ∈ Finset.univ.erase s, bad k)
  linarith

end Landscapes
