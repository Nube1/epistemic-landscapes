import Landscapes.Basic

/-! Theorem 1: finite-sample selection, and its almost-sure form. No condition on the probability space is needed. -/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Landscapes

/-- Hoeffding's bound for a two-point law on `{-B, B}` with mean `g`. -/
theorem two_point_mgf {B g v : ℝ} (hB : 0 < B) (hg0 : -B ≤ g) (hg1 : g ≤ B) :
    (B - g) / (2 * B) * Real.exp (v * B) + (B + g) / (2 * B) * Real.exp (-(v * B)) ≤ Real.exp (-(v * g) + v ^ 2 * B ^ 2 / 2) := by
  set w := (B + g) / (2 * B) with hw
  have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
  have hw1 : w ≤ 1 := by rw [hw, div_le_one (by linarith)]; linarith
  have hw' : (B - g) / (2 * B) = 1 - w := by rw [hw]; field_simp; ring
  let ν : Measure ℝ := ENNReal.ofReal (1 - w) • Measure.dirac (-B) + ENNReal.ofReal w • Measure.dirac B
  haveI : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hw0]; simp⟩
  have hint : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = (1 - w) * f (-B) + w * f B := by
    intro f
    have i1 : Integrable f (ENNReal.ofReal (1 - w) • Measure.dirac (-B)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have i2 : Integrable f (ENNReal.ofReal w • Measure.dirac B) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure i1 i2, integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hw0, smul_eq_mul, smul_eq_mul]
  have hmean : ∫ x, x ∂ν = g := by rw [hint fun x => x, hw]; field_simp; ring
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := ν) (X := fun x => x) (a := -B) (b := B) aemeasurable_id (by
    simp only [ν]
    rw [ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact ⟨le_rfl, by linarith⟩) _,
      Measure.ae_smul_measure (by rw [ae_dirac_eq]; exact ⟨by linarith, le_rfl⟩) _⟩)
  have h := hsub.mgf_le (-v)
  unfold mgf at h
  rw [hmean, hint fun x => Real.exp (-v * (x - g))] at h
  have hc : (((‖B - -B‖₊ / 2) ^ 2 : NNReal) : ℝ) = B ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs, sub_neg_eq_add, abs_of_pos (by linarith)]; ring
  rw [hc] at h
  have e1 : Real.exp (v * B) = Real.exp (-v * (-B - g)) * Real.exp (-(v * g)) := by rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(v * B)) = Real.exp (-v * (B - g)) * Real.exp (-(v * g)) := by rw [← Real.exp_add]; ring_nf
  have e3 : Real.exp (-(v * g) + v ^ 2 * B ^ 2 / 2) = Real.exp (B ^ 2 * (-v) ^ 2 / 2) * Real.exp (-(v * g)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hw', e1, e2, e3]
  have := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(v * g))).le
  linarith

/-- The exponential lies below its chord on `[-B, B]`. -/
theorem exp_chord {B v z : ℝ} (hB : 0 < B) (h0 : -B ≤ z) (h1 : z ≤ B) :
    Real.exp (-(v * z)) ≤ (B - z) / (2 * B) * Real.exp (v * B) + (B + z) / (2 * B) * Real.exp (-(v * B)) := by
  have h := convexOn_exp.2 (Set.mem_univ (v * B)) (Set.mem_univ (-(v * B)))
    (div_nonneg (by linarith) (by linarith) : 0 ≤ (B - z) / (2 * B)) (div_nonneg (by linarith) (by linarith) : 0 ≤ (B + z) / (2 * B))
    (by field_simp; ring)
  simp only [smul_eq_mul] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  field_simp; ring

section Step
variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {B g : ℝ}

/-- The conditional mean of the exponential lies below the chord at the conditional mean. -/
theorem cond_chord (hm : m ≤ mΩ) {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y μ) (hB : 0 < B)
    (hb : ∀ᵐ ω ∂μ, |Y ω| ≤ B) {v : ℝ} (hv : 0 ≤ v) :
    ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (-(v * Y ω))|m]) ω ≤ (Real.exp (v * B) + Real.exp (-(v * B))) / 2
      + (Real.exp (-(v * B)) - Real.exp (v * B)) / (2 * B) * (μ[Y|m]) ω := by
  have hYi : Integrable Y μ := Integrable.of_bound hY B (by simpa [Real.norm_eq_abs] using hb)
  set P := Real.exp (v * B) with hP
  set Q := Real.exp (-(v * B)) with hQ
  have hPQ : Q ≤ P := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hv hB.le])
  have hEm : AEStronglyMeasurable (fun ω => Real.exp (-(v * Y ω))) μ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).comp_aestronglyMeasurable hY
  have hEi : Integrable (fun ω => Real.exp (-(v * Y ω))) μ := by
    refine Integrable.of_bound hEm P ?_
    filter_upwards [hb] with ω h
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hP]
    exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp h).1])
  have hLi : Integrable (fun ω => (P + Q) / 2 + (Q - P) / (2 * B) * Y ω) μ := (integrable_const _).add (hYi.const_mul _)
  have hle : ∀ᵐ ω ∂μ, Real.exp (-(v * Y ω)) ≤ (P + Q) / 2 + (Q - P) / (2 * B) * Y ω := by
    filter_upwards [hb] with ω h
    refine (exp_chord (v := v) hB (abs_le.mp h).1 (abs_le.mp h).2).trans (le_of_eq ?_)
    rw [← hP, ← hQ]; field_simp; ring
  have h1 := condExp_mono (m := m) hEi hLi hle
  have h2 : μ[fun ω => (P + Q) / 2 + (Q - P) / (2 * B) * Y ω|m] =ᵐ[μ] fun ω => (P + Q) / 2 + (Q - P) / (2 * B) * (μ[Y|m]) ω := by
    have a := condExp_add (m := m) (integrable_const ((P + Q) / 2) : Integrable (fun _ : Ω => (P + Q) / 2) μ) (hYi.smul ((Q - P) / (2 * B)))
    have b := condExp_smul (μ := μ) ((Q - P) / (2 * B)) Y m
    have c := condExp_const (μ := μ) hm ((P + Q) / 2)
    have e : (fun ω => (P + Q) / 2 + (Q - P) / (2 * B) * Y ω) = (fun _ : Ω => (P + Q) / 2) + ((Q - P) / (2 * B)) • Y := by
      funext ω; simp [smul_eq_mul]
    rw [e]
    filter_upwards [a, b] with ω ha hb'
    rw [ha, Pi.add_apply, hb', c]; simp [smul_eq_mul]
  filter_upwards [h1, h2] with ω a b
  exact a.trans b.le

/-- The chord at `g` lies below Hoeffding's bound. -/
theorem chord_le {v : ℝ} (hB : 0 < B) (hg0 : -B ≤ g) (hg1 : g ≤ B) :
    (Real.exp (v * B) + Real.exp (-(v * B))) / 2 + (Real.exp (-(v * B)) - Real.exp (v * B)) / (2 * B) * g
      ≤ Real.exp (-(v * g) + v ^ 2 * B ^ 2 / 2) := by
  refine le_trans (le_of_eq ?_) (two_point_mgf (v := v) hB hg0 hg1)
  field_simp; ring

/-- One conditional step: `E[exp(-vZ) | ℱ] ≤ exp(-vg + v²B²/2)` when `|Z| ≤ B` and `E[Z | ℱ] ≥ g`. -/
theorem cond_step (hm : m ≤ mΩ) {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y μ) (hB : 0 < B)
    (hb : ∀ᵐ ω ∂μ, |Y ω| ≤ B) (hg0 : -B ≤ g) (hg1 : g ≤ B) (hg : ∀ᵐ ω ∂μ, g ≤ (μ[Y|m]) ω) {v : ℝ} (hv : 0 ≤ v) :
    ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (-(v * Y ω))|m]) ω ≤ Real.exp (-(v * g) + v ^ 2 * B ^ 2 / 2) := by
  filter_upwards [cond_chord hm hY hB hb hv, hg] with ω a c
  refine a.trans (le_trans ?_ (chord_le (v := v) hB hg0 hg1))
  have hPQ : Real.exp (-(v * B)) ≤ Real.exp (v * B) := Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hv hB.le])
  have hneg : (Real.exp (-(v * B)) - Real.exp (v * B)) / (2 * B) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have := mul_le_mul_of_nonpos_left c hneg
  linarith

/-- The conditional mean of a variable bounded by `B` is bounded by `B`. -/
theorem cond_mean_bounded (hB : 0 < B) {Y : Ω → ℝ} (hb : ∀ᵐ ω ∂μ, |Y ω| ≤ B) : ∀ᵐ ω ∂μ, |(μ[Y|m]) ω| ≤ B :=
  ae_bdd_condExp_of_ae_bdd (R := ⟨B, hB.le⟩) hb

/-- The same step centred at the conditional mean itself, which may be random. -/
theorem cond_step_centred (hm : m ≤ mΩ) {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y μ) (hB : 0 < B)
    (hb : ∀ᵐ ω ∂μ, |Y ω| ≤ B) {v : ℝ} (hv : 0 ≤ v) :
    ∀ᵐ ω ∂μ, (μ[fun ω => Real.exp (-(v * Y ω))|m]) ω ≤ Real.exp (-(v * (μ[Y|m]) ω) + v ^ 2 * B ^ 2 / 2) := by
  filter_upwards [cond_chord hm hY hB hb hv, cond_mean_bounded (m := m) hB hb] with ω a c
  exact a.trans (chord_le hB (abs_le.mp c).1 (abs_le.mp c).2)

end Step

section Process
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {Z : ℕ → Ω → ℝ} {B g : ℝ}

/-- The hypotheses of Theorem 1 for one competitor. -/
structure HasGap (ℱ : Filtration ℕ mΩ) (μ : Measure Ω) (Z : ℕ → Ω → ℝ) (B g : ℝ) : Prop where
  adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (Z t)
  bounded : ∀ t, ∀ᵐ ω ∂μ, |Z t ω| ≤ B
  gap : ∀ t, ∀ᵐ ω ∂μ, g ≤ (μ[Z t|ℱ t]) ω

omit [IsProbabilityMeasure μ] in
theorem HasGap.sum_measurable (h : HasGap ℱ μ Z B g) (n : ℕ) : StronglyMeasurable[ℱ n] fun ω => ∑ t ∈ Finset.range n, Z t ω :=
  Finset.stronglyMeasurable_fun_sum _ fun t ht => (h.adapted t).mono (ℱ.mono (Finset.mem_range.mp ht))

omit [IsProbabilityMeasure μ] in
theorem HasGap.sum_bounded (h : HasGap ℱ μ Z B g) (n : ℕ) : ∀ᵐ ω ∂μ, |∑ t ∈ Finset.range n, Z t ω| ≤ n * B := by
  filter_upwards [ae_all_iff.mpr h.bounded] with ω hω
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => hω t).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem HasGap.exp_integrable (h : HasGap ℱ μ Z B g) {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    Integrable (fun ω => Real.exp (-(v * ∑ t ∈ Finset.range n, Z t ω))) μ := by
  refine Integrable.of_bound ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).comp_aestronglyMeasurable
    ((h.sum_measurable n).mono (ℱ.le n)).aestronglyMeasurable) (Real.exp (v * (n * B))) ?_
  filter_upwards [h.sum_bounded n] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hω).1])

theorem HasGap.exp_bound (h : HasGap ℱ μ Z B g) (hB : 0 < B) (hg0 : -B ≤ g) (hg1 : g ≤ B) {v : ℝ} (hv : 0 ≤ v) (n : ℕ) :
    ∫ ω, Real.exp (-(v * ∑ t ∈ Finset.range n, Z t ω)) ∂μ ≤ Real.exp (-(v * g) + v ^ 2 * B ^ 2 / 2) ^ n := by
  set C := Real.exp (-(v * g) + v ^ 2 * B ^ 2 / 2)
  induction n with
  | zero => simp
  | succ n ih =>
    set W : Ω → ℝ := fun ω => Real.exp (-(v * ∑ t ∈ Finset.range n, Z t ω)) with hW
    set E : Ω → ℝ := fun ω => Real.exp (-(v * Z n ω)) with hE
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
    have hstep := cond_step (ℱ.le n) hZm hB (h.bounded n) hg0 hg1 (h.gap n) hv
    rw [hsplit, ← integral_condExp (ℱ.le n), integral_congr_ae hpull]
    calc ∫ ω, (W * μ[E|ℱ n]) ω ∂μ ≤ ∫ ω, W ω * C ∂μ := by
          refine integral_mono_ae (integrable_condExp.congr hpull) ((h.exp_integrable hv n).mul_const C) ?_
          filter_upwards [hstep] with ω hω
          exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
      _ = (∫ ω, W ω ∂μ) * C := integral_mul_const _ _
      _ ≤ C ^ n * C := mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = C ^ (n + 1) := (pow_succ _ _).symm

/-- Tail bound for one competitor. -/
theorem HasGap.tail (h : HasGap ℱ μ Z B g) (hB : 0 < B) (hg0 : -B ≤ g) (hg1 : g ≤ B) {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) :
    μ.real {ω | ∑ t ∈ Finset.range n, Z t ω ≤ n * g - z} ≤ Real.exp (-(z ^ 2 / (2 * n * B ^ 2))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set v := z / (n * B ^ 2) with hv
  have hv0 : 0 ≤ v := by positivity
  have hi := h.exp_integrable hv0 n
  have h1 := measure_le_le_exp_mul_mgf (μ := μ) (X := fun ω => ∑ t ∈ Finset.range n, Z t ω) (t := -v) (n * g - z)
    (by linarith) (by simpa only [neg_mul] using hi)
  refine h1.trans ?_
  have h2 := h.exp_bound hB hg0 hg1 hv0 n
  unfold mgf
  simp only [neg_mul, neg_neg]
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1
  rw [hv]; field_simp; ring

end Process

section Posterior
variable {ι : Type*} [Fintype ι]

/-- Bayes weights after `n` likelihoods, in closed form. -/
noncomputable def posterior (π₀ : ι → ℝ) (p : ℕ → ι → ℝ) (n : ℕ) (k : ι) : ℝ :=
  π₀ k * (∏ t ∈ Finset.range n, p t k) / ∑ j, π₀ j * ∏ t ∈ Finset.range n, p t j

theorem posterior_den_pos [Nonempty ι] {π₀ : ι → ℝ} {p : ℕ → ι → ℝ} (h0 : ∀ k, 0 < π₀ k) (hp : ∀ t k, 0 < p t k) (n : ℕ) :
    0 < ∑ j, π₀ j * ∏ t ∈ Finset.range n, p t j :=
  Finset.sum_pos (fun j _ => mul_pos (h0 j) (Finset.prod_pos fun t _ => hp t j)) Finset.univ_nonempty

/-- The closed form satisfies the sequential update of the paper. -/
theorem posterior_update [Nonempty ι] {π₀ : ι → ℝ} {p : ℕ → ι → ℝ} (h0 : ∀ k, 0 < π₀ k) (hp : ∀ t k, 0 < p t k) (n : ℕ) (k : ι) :
    posterior π₀ p (n + 1) k = posterior π₀ p n k * p n k / ∑ j, posterior π₀ p n j * p n j := by
  have hd := posterior_den_pos h0 hp n
  have hd' := posterior_den_pos h0 hp (n + 1)
  have e : ∑ j, posterior π₀ p n j * p n j
      = (∑ j, π₀ j * ∏ t ∈ Finset.range (n + 1), p t j) / ∑ j, π₀ j * ∏ t ∈ Finset.range n, p t j := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold posterior; rw [Finset.prod_range_succ]; ring
  rw [e]
  unfold posterior
  rw [Finset.prod_range_succ]
  field_simp

theorem posterior_isLaw [Nonempty ι] {π₀ : ι → ℝ} {p : ℕ → ι → ℝ} (h0 : ∀ k, 0 < π₀ k) (hp : ∀ t k, 0 < p t k) (n : ℕ) :
    IsLaw (posterior π₀ p n) where
  nonneg k := div_nonneg (mul_nonneg (h0 k).le (Finset.prod_nonneg fun t _ => (hp t k).le)) (posterior_den_pos h0 hp n).le
  sum_one := by unfold posterior; rw [← Finset.sum_div]; exact div_self (posterior_den_pos h0 hp n).ne'

/-- Deterministic half of Theorem 1: if every competitor trails by at least `L` in summed log likelihood, the leading
weight obeys the printed bound. -/
theorem posterior_lower [DecidableEq ι] {π₀ : ι → ℝ} {p : ℕ → ι → ℝ} (h0 : ∀ k, 0 < π₀ k) (h1 : ∑ k, π₀ k = 1)
    (hp : ∀ t k, 0 < p t k) (n : ℕ) (s : ι) {L : ℝ} (h : ∀ k, k ≠ s → L ≤ ∑ t ∈ Finset.range n, Real.log (p t s / p t k)) :
    (1 + (1 - π₀ s) / π₀ s * Real.exp (-L))⁻¹ ≤ posterior π₀ p n s := by
  haveI : Nonempty ι := ⟨s⟩
  set P : ι → ℝ := fun k => ∏ t ∈ Finset.range n, p t k with hP
  have hPpos : ∀ k, 0 < P k := fun k => Finset.prod_pos fun t _ => hp t k
  have hk : ∀ k, k ≠ s → P k ≤ P s * Real.exp (-L) := by
    intro k hks
    have e : ∑ t ∈ Finset.range n, Real.log (p t s / p t k) = Real.log (P s / P k) := by
      rw [hP, ← Finset.prod_div_distrib, Real.log_prod _ _ fun t _ => (div_pos (hp t s) (hp t k)).ne']
    have h2 := h k hks
    rw [e, Real.le_log_iff_exp_le (div_pos (hPpos s) (hPpos k)), le_div_iff₀ (hPpos k)] at h2
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos L)]; linarith
  have hsum : ∑ j, π₀ j * P j ≤ π₀ s * P s + (1 - π₀ s) * (P s * Real.exp (-L)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
    have e : 1 - π₀ s = ∑ k ∈ Finset.univ.erase s, π₀ k := by
      rw [← h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]; ring
    rw [e, Finset.sum_mul]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k hks => ?_)
    exact mul_le_mul_of_nonneg_left (hk k (Finset.ne_of_mem_erase hks)) (h0 k).le
  have hd := posterior_den_pos h0 hp n
  have hle1 : π₀ s ≤ 1 := by rw [← h1]; exact Finset.single_le_sum (fun k _ => (h0 k).le) (Finset.mem_univ s)
  have hq : 0 < 1 + (1 - π₀ s) / π₀ s * Real.exp (-L) := by
    have : 0 ≤ (1 - π₀ s) / π₀ s * Real.exp (-L) := mul_nonneg (div_nonneg (by linarith) (h0 s).le) (Real.exp_pos _).le
    linarith
  show _ ≤ π₀ s * P s / ∑ j, π₀ j * P j
  rw [inv_eq_one_div, div_le_div_iff₀ hq hd, one_mul]
  refine hsum.trans (le_of_eq ?_)
  have := (h0 s).ne'
  field_simp

end Posterior

section Selection
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {ι : Type*} [Fintype ι] [DecidableEq ι] {B g : ℝ}

/-- `p t ω k` is the density that model `k` gives the observation at time `t + 1`. -/
theorem all_competitors {p : ℕ → Ω → ι → ℝ} {s : ι} (hB : 0 < B) (hg0 : -B ≤ g) (hg1 : g ≤ B)
    (h : ∀ k, k ≠ s → HasGap ℱ μ (fun t ω => Real.log (p t ω s / p t ω k)) B g) {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 ≤ z) :
    μ.real {ω | ∃ k, k ≠ s ∧ ∑ t ∈ Finset.range n, Real.log (p t ω s / p t ω k) ≤ n * g - z}
      ≤ (Fintype.card ι - 1) * Real.exp (-(z ^ 2 / (2 * n * B ^ 2))) := by
  have hsub : {ω | ∃ k, k ≠ s ∧ ∑ t ∈ Finset.range n, Real.log (p t ω s / p t ω k) ≤ n * g - z}
      ⊆ ⋃ k ∈ Finset.univ.erase s, {ω | ∑ t ∈ Finset.range n, Real.log (p t ω s / p t ω k) ≤ n * g - z} := by
    rintro ω ⟨k, hk, hω⟩
    simp only [Set.mem_iUnion]
    exact ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, hω⟩
  refine (measureReal_mono hsub).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun k hk => (h k (Finset.ne_of_mem_erase hk)).tail hB hg0 hg1 hn hz).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨s⟩), Nat.cast_one]

/-- Theorem 1. -/
theorem finite_sample_selection {p : ℕ → Ω → ι → ℝ} (hp : ∀ t ω k, 0 < p t ω k) {π₀ : ι → ℝ} (h0 : ∀ k, 0 < π₀ k)
    (h1 : ∑ k, π₀ k = 1) {s : ι} (hK : 2 ≤ Fintype.card ι) (hB : 0 < B) (hg0 : 0 < g) (hg1 : g ≤ B)
    (h : ∀ k, k ≠ s → HasGap ℱ μ (fun t ω => Real.log (p t ω s / p t ω k)) B g) {n : ℕ} (hn : 0 < n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    1 - α ≤ μ.real {ω | (1 + (1 - π₀ s) / π₀ s
      * Real.exp (-(n * g - B * √(2 * n * Real.log ((Fintype.card ι - 1) / α)))))⁻¹ ≤ posterior π₀ (fun t => p t ω) n s} := by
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
  have hbad := all_competitors hB (by linarith) hg1 h hn hz0
  rw [hz2, Real.exp_neg, Real.exp_log (by linarith)] at hbad
  have hbad' : (Fintype.card ι - 1 : ℝ) * q⁻¹ = α := by
    rw [hq]; have : (Fintype.card ι - 1 : ℝ) ≠ 0 := by linarith
    field_simp
  rw [hbad'] at hbad
  set good := {ω | (1 + (1 - π₀ s) / π₀ s * Real.exp (-(n * g - z)))⁻¹ ≤ posterior π₀ (fun t => p t ω) n s}
  set bad := {ω | ∃ k, k ≠ s ∧ ∑ t ∈ Finset.range n, Real.log (p t ω s / p t ω k) ≤ n * g - z}
  have hcover : (Set.univ : Set Ω) ⊆ good ∪ bad := by
    intro ω _
    by_cases hω : ω ∈ bad
    · exact Or.inr hω
    · refine Or.inl (posterior_lower h0 h1 (fun t k => hp t ω k) n s fun k hk => ?_)
      by_contra hc
      exact hω ⟨k, hk, (not_le.mp hc).le⟩
  have h3 := measureReal_mono (μ := μ) hcover
  rw [measureReal_univ_eq_one] at h3
  have h4 := measureReal_union_le (μ := μ) good bad
  linarith

/-- The almost-sure form: eventually the remaining weight is below `(1 - π)/π · exp(-ng/2)`. -/
theorem almost_sure_selection {p : ℕ → Ω → ι → ℝ} (hp : ∀ t ω k, 0 < p t ω k) {π₀ : ι → ℝ} (h0 : ∀ k, 0 < π₀ k)
    (h1 : ∑ k, π₀ k = 1) {s : ι} (hB : 0 < B) (hg0 : 0 < g) (hg1 : g ≤ B)
    (h : ∀ k, k ≠ s → HasGap ℱ μ (fun t ω => Real.log (p t ω s / p t ω k)) B g) :
    ∀ᵐ ω ∂μ, (∀ᶠ n : ℕ in atTop, 1 - posterior π₀ (fun t => p t ω) n s ≤ (1 - π₀ s) / π₀ s * Real.exp (-(n * (g / 2)))) ∧
      Tendsto (fun n => posterior π₀ (fun t => p t ω) n s) atTop (𝓝 1) := by
  haveI : Nonempty ι := ⟨s⟩
  have hle1 : π₀ s ≤ 1 := by rw [← h1]; exact Finset.single_le_sum (fun k _ => (h0 k).le) (Finset.mem_univ s)
  have hcard : (0:ℝ) ≤ Fintype.card ι - 1 := by
    have : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
    linarith
  set bad : ℕ → Set Ω := fun n =>
    {ω | ∃ k, k ≠ s ∧ ∑ t ∈ Finset.range (n + 1), Real.log (p t ω s / p t ω k) ≤ (n + 1 : ℕ) * g - (n + 1 : ℕ) * (g / 2)}
  set r := Real.exp (-(g ^ 2 / (8 * B ^ 2))) with hr
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; have : 0 < g ^ 2 / (8 * B ^ 2) := by positivity
                         linarith
  have hbad : ∀ n, μ.real (bad n) ≤ (Fintype.card ι - 1) * r ^ (n + 1) := by
    intro n
    have hn' : (0:ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    refine (all_competitors hB (by linarith) hg1 h (Nat.succ_pos n) (by positivity)).trans (le_of_eq ?_)
    rw [hr, ← Real.exp_nat_mul]
    congr 2
    field_simp; ring
  have hsummable : Summable fun n : ℕ => (Fintype.card ι - 1 : ℝ) * r ^ (n + 1) :=
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (Real.exp_pos _).le hr1)).mul_left _
  have hfin : ∑' n, μ (bad n) ≠ ⊤ := by
    have hs2 : Summable fun n => μ.real (bad n) := Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) hbad hsummable
    have e : ∀ n, μ (bad n) = ENNReal.ofReal (μ.real (bad n)) := fun n => (ofReal_measureReal (measure_ne_top _ _)).symm
    simp only [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs2]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  have hev : ∀ᶠ n : ℕ in atTop, 1 - posterior π₀ (fun t => p t ω) n s ≤ (1 - π₀ s) / π₀ s * Real.exp (-(n * (g / 2))) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    refine eventually_atTop.mpr ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hgood : ∀ k, k ≠ s → ((m + 1 : ℕ):ℝ) * (g / 2) ≤ ∑ t ∈ Finset.range (m + 1), Real.log (p t ω s / p t ω k) := by
      intro k hk
      by_contra hc
      refine hN m (by omega) ⟨k, hk, (not_le.mp hc).le.trans (le_of_eq ?_)⟩
      ring
    have hl := posterior_lower h0 h1 (fun t k => hp t ω k) (m + 1) s hgood
    set x := (1 - π₀ s) / π₀ s * Real.exp (-(((m + 1 : ℕ):ℝ) * (g / 2)))
    have hx : 0 ≤ x := mul_nonneg (div_nonneg (by linarith) (h0 s).le) (Real.exp_pos _).le
    have h5 : 1 - x ≤ (1 + x)⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by linarith)]; nlinarith
    linarith
  refine ⟨hev, ?_⟩
  have hup : ∀ n, posterior π₀ (fun t => p t ω) n s ≤ 1 := fun n => by
    have hl := posterior_isLaw h0 (fun t k => hp t ω k) n
    rw [← hl.sum_one]; exact Finset.single_le_sum (fun k _ => hl.nonneg k) (Finset.mem_univ s)
  have hexp : Tendsto (fun n : ℕ => 1 - (1 - π₀ s) / π₀ s * Real.exp (-(n * (g / 2)))) atTop (𝓝 1) := by
    have a : Tendsto (fun n : ℕ => (n:ℝ) * (g / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith)
    have b := (Real.tendsto_exp_neg_atTop_nhds_zero.comp a).const_mul ((1 - π₀ s) / π₀ s)
    have c := b.const_sub 1
    simpa using c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp tendsto_const_nhds ?_ (Eventually.of_forall hup)
  filter_upwards [hev] with n hn
  linarith

/-- Finite-horizon control: conditional bounds add up over the periods. -/
theorem horizon_bound {A : ℕ → Set Ω} (hA : ∀ t, MeasurableSet (A t)) {α : ℕ → ℝ}
    (h : ∀ t, ∀ᵐ ω ∂μ, (μ[(A t).indicator fun _ => (1:ℝ)|ℱ t]) ω ≤ α t) (T : ℕ) :
    μ.real (⋃ t ∈ Finset.range T, A t) ≤ min 1 (∑ t ∈ Finset.range T, α t) := by
  refine le_min measureReal_le_one ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun t _ => ?_))
  have e : ∫ ω, (μ[(A t).indicator fun _ => (1:ℝ)|ℱ t]) ω ∂μ = μ.real (A t) := by
    rw [integral_condExp (ℱ.le t), integral_indicator (hA t)]; simp
  rw [← e]
  calc _ ≤ ∫ _, α t ∂μ := integral_mono_ae integrable_condExp (integrable_const _) (h t)
    _ = α t := by simp

end Selection

end Landscapes
