import Landscapes.Hellinger

/-! Supplement, Section S7: Hellinger error of empirical frequencies. -/

open MeasureTheory ProbabilityTheory Finset

namespace Landscapes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {κ : Type*} [Fintype κ]
  [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

/-- Indicator that draw `i` equals `x`, and the empirical frequency of `x` in `n` draws. -/
def hit (X : ℕ → Ω → κ) (x : κ) (i : ℕ) (ω : Ω) : ℝ := if X i ω = x then 1 else 0
noncomputable def freq (X : ℕ → Ω → κ) (n : ℕ) (ω : Ω) (x : κ) : ℝ := (∑ i ∈ range n, hit X x i ω) / n

theorem hit_meas {X : ℕ → Ω → κ} (hX : ∀ i, Measurable (X i)) (x : κ) (i : ℕ) : Measurable (hit X x i) :=
  Measurable.ite (hX i (measurableSet_singleton x)) measurable_const measurable_const

theorem hit_memLp {X : ℕ → Ω → κ} (hX : ∀ i, Measurable (X i)) (x : κ) (i : ℕ) : MemLp (hit X x i) 2 μ :=
  MemLp.of_bound (hit_meas hX x i).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => by
    unfold hit; split_ifs <;> simp)

theorem hit_mean {X : ℕ → Ω → κ} (hX : ∀ i, Measurable (X i)) (x : κ) (i : ℕ) :
    ∫ ω, hit X x i ω ∂μ = μ.real (X i ⁻¹' {x}) := by
  have e : hit X x i = (X i ⁻¹' {x}).indicator fun _ => (1:ℝ) := by
    funext ω; simp [hit, Set.indicator]
  rw [e, integral_indicator (hX i (measurableSet_singleton x))]; simp

/-- Variance of an empirical frequency. -/
theorem freq_error {X : ℕ → Ω → κ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {p : κ → ℝ}
    (hlaw : ∀ i x, μ.real (X i ⁻¹' {x}) = p x) {n : ℕ} (hn : 0 < n) (x : κ) :
    Integrable (fun ω => (freq X n ω x - p x) ^ 2) μ ∧ ∫ ω, (freq X n ω x - p x) ^ 2 ∂μ = p x * (1 - p x) / n := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hS : MemLp (∑ i ∈ range n, hit X x i) 2 μ := memLp_finset_sum' _ fun i _ => hit_memLp hX x i
  have hSmean : ∫ ω, (∑ i ∈ range n, hit X x i) ω ∂μ = n * p x := by
    simp only [Finset.sum_apply]
    rw [integral_finset_sum _ fun i _ => (hit_memLp hX x i).integrable one_le_two]
    simp only [hit_mean hX, hlaw, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hvar1 : ∀ i, variance (hit X x i) μ = p x * (1 - p x) := by
    intro i
    rw [variance_eq_sub (hit_memLp hX x i)]
    have : hit X x i ^ 2 = hit X x i := by funext ω; simp only [Pi.pow_apply, hit]; split_ifs <;> simp
    rw [this, hit_mean hX, hlaw]; ring
  have hvar : variance (∑ i ∈ range n, hit X x i) μ = n * (p x * (1 - p x)) := by
    rw [IndepFun.variance_sum (fun i _ => hit_memLp hX x i) fun i _ j _ hij => ?_]
    · simp only [hvar1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · exact (hind.indepFun hij).comp (φ := fun y => if y = x then (1:ℝ) else 0) (ψ := fun y => if y = x then (1:ℝ) else 0)
        (Measurable.ite (measurableSet_singleton x) measurable_const measurable_const)
        (Measurable.ite (measurableSet_singleton x) measurable_const measurable_const)
  rw [variance_eq_integral hS.aemeasurable, hSmean] at hvar
  have e : (fun ω => (freq X n ω x - p x) ^ 2)
      = fun ω => ((∑ i ∈ range n, hit X x i) ω - n * p x) ^ 2 * (1 / (n:ℝ) ^ 2) := by
    funext ω; unfold freq; rw [Finset.sum_apply]; field_simp
  rw [e]
  refine ⟨((hS.sub (memLp_const (n * p x))).integrable_sq).mul_const _, ?_⟩
  rw [integral_mul_const, hvar]; field_simp

/-- Theorem S7.1, first part: the mean squared Hellinger error is at most `(s - 1)/(2n)`, where `s` is the number of
outcomes with positive probability. -/
theorem mean_hellinger_error {X : ℕ → Ω → κ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {p : κ → ℝ} (hp : IsLaw p)
    (hlaw : ∀ i x, μ.real (X i ⁻¹' {x}) = p x) {n : ℕ} (hn : 0 < n) :
    Integrable (fun ω => hellSq (freq X n ω) p) μ ∧
    ∫ ω, hellSq (freq X n ω) p ∂μ ≤ ((#{x | 0 < p x} : ℝ) - 1) / (2 * n) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hFlaw : ∀ ω, IsLaw (freq X n ω) := fun ω => by
    refine ⟨fun x => div_nonneg (Finset.sum_nonneg fun i _ => by unfold hit; split_ifs <;> norm_num) hn'.le, ?_⟩
    unfold freq
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [hit, hn'.ne']
  have hint : Integrable (fun ω => hellSq (freq X n ω) p) μ := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (Filter.Eventually.of_forall fun ω => ?_)
    · unfold hellSq affinity freq
      refine measurable_const.sub (Finset.measurable_fun_sum _ fun x _ => Real.measurable_sqrt.comp ?_)
      exact ((Finset.measurable_fun_sum _ fun i _ => hit_meas hX x i).div_const _).mul_const _
    · rw [Real.norm_eq_abs, abs_of_nonneg (hellSq_nonneg (hFlaw ω) hp)]; exact hellSq_le_one _ _
  refine ⟨hint, ?_⟩
  -- outcomes of probability zero are never seen
  have hzero : ∀ x, p x = 0 → ∀ᵐ ω ∂μ, freq X n ω x = 0 := by
    intro x hx
    obtain ⟨hi, he⟩ := freq_error hX hind hlaw hn x
    rw [hx, zero_mul, zero_div] at he
    have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) (by simpa [hx] using hi)).mp (by simpa [hx] using he)
    filter_upwards [this] with ω hω
    simpa using hω
  have hbound : ∀ᵐ ω ∂μ, hellSq (freq X n ω) p ≤ ∑ x with 0 < p x, 1 / (2 * p x) * (freq X n ω x - p x) ^ 2 := by
    have hz : ∀ᵐ ω ∂μ, ∀ x, p x = 0 → freq X n ω x = 0 := by
      rw [ae_all_iff]; intro x
      by_cases hx : p x = 0
      · filter_upwards [hzero x hx] with ω h _ using h
      · exact Filter.Eventually.of_forall fun ω h => absurd h hx
    filter_upwards [hz] with ω hω
    have h2 := sum_sub_sq (hFlaw ω) hp
    have : hellSq (freq X n ω) p = ∑ x, 1 / 2 * (√(freq X n ω x) - √(p x)) ^ 2 := by rw [← Finset.mul_sum, h2]; ring
    rw [this, Finset.sum_filter]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : 0 < p x
    · rw [if_pos hx]
      set a := √(freq X n ω x)
      set b := √(p x)
      have ha : a ^ 2 = freq X n ω x := Real.sq_sqrt ((hFlaw ω).nonneg x)
      have hb : b ^ 2 = p x := Real.sq_sqrt hx.le
      have ha0 : 0 ≤ a := Real.sqrt_nonneg _
      have hb0 : 0 < b := Real.sqrt_pos.mpr hx
      rw [← ha, ← hb, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      have e : (a ^ 2 - b ^ 2) ^ 2 = (a - b) ^ 2 * (a + b) ^ 2 := by ring
      rw [e]
      nlinarith [mul_nonneg (sq_nonneg (a - b)) (by nlinarith : 0 ≤ (a + b) ^ 2 - b ^ 2)]
    · have hx0 : p x = 0 := le_antisymm (not_lt.mp hx) (hp.nonneg x)
      rw [if_neg hx, hω x hx0, hx0]; simp
  have hI : ∀ x ∈ ({x | 0 < p x} : Finset κ), Integrable (fun ω => 1 / (2 * p x) * (freq X n ω x - p x) ^ 2) μ :=
    fun x _ => (freq_error hX hind hlaw hn x).1.const_mul _
  refine (integral_mono_ae hint (integrable_finset_sum _ hI) hbound).trans (le_of_eq ?_)
  rw [integral_finset_sum _ hI]
  have e : ∀ x ∈ ({x | 0 < p x} : Finset κ), ∫ ω, 1 / (2 * p x) * (freq X n ω x - p x) ^ 2 ∂μ = (1 - p x) / (2 * n) := by
    intro x hx
    have hx' : p x ≠ 0 := (Finset.mem_filter.mp hx).2.ne'
    rw [integral_const_mul, (freq_error hX hind hlaw hn x).2]; field_simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ∑ x with 0 < p x, p x = 1 := by
    rw [← hp.sum_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rfl
    · exact le_antisymm (hp.nonneg x) (not_lt.mp h)
  rw [this]

/-- Theorem S7.1, second part: `Hell² ≤ (s - 1)/(2nα)` fails with probability at most `α`. -/
theorem hellinger_radius {X : ℕ → Ω → κ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) {p : κ → ℝ} (hp : IsLaw p)
    (hlaw : ∀ i x, μ.real (X i ⁻¹' {x}) = p x) {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) (hs : 2 ≤ #{x | 0 < p x}) :
    μ.real {ω | ((#{x | 0 < p x} : ℝ) - 1) / (2 * n * α) ≤ hellSq (freq X n ω) p} ≤ α := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs' : (0:ℝ) < (#{x | 0 < p x} : ℝ) - 1 := by
    have : (2:ℝ) ≤ (#{x | 0 < p x} : ℝ) := by exact_mod_cast hs
    linarith
  obtain ⟨hi, he⟩ := mean_hellinger_error hX hind hp hlaw hn
  have hFlaw : ∀ ω, IsLaw (freq X n ω) := fun ω => by
    refine ⟨fun x => div_nonneg (Finset.sum_nonneg fun i _ => by unfold hit; split_ifs <;> norm_num) hn'.le, ?_⟩
    unfold freq
    rw [← Finset.sum_div, Finset.sum_comm]
    simp [hit, hn'.ne']
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall fun ω => hellSq_nonneg (hFlaw ω) hp) hi
    (((#{x | 0 < p x} : ℝ) - 1) / (2 * n * α))
  have h2 := hm.trans he
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)] at h2
  have h3 : ((#{x | 0 < p x} : ℝ) - 1) * (2 * n) * μ.real {ω | ((#{x | 0 < p x} : ℝ) - 1) / (2 * n * α) ≤ hellSq (freq X n ω) p}
      ≤ ((#{x | 0 < p x} : ℝ) - 1) * (2 * n) * α := by
    unfold Measure.real; linarith
  exact le_of_mul_le_mul_left h3 (by positivity)

end Landscapes
