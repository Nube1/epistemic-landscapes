import Landscapes.Hellinger

/-! Section 4.7: what coverage and diversity say about the probability of a loss. -/

open Finset

namespace Landscapes

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Proposition 15: coverage by a stress law bounds the probability of the event. -/
theorem robust_loss [DecidableEq κ] {P S : κ → ℝ} (hP : IsLaw P) (hS : IsLaw S) (A : Finset κ) {ε α : ℝ}
    (hε : hell P S ≤ ε) (hs : ∑ x ∈ A, S x ≤ α - √2 * ε) : ∑ x ∈ A, P x ≤ α := by
  have h := event_sq_le hP hS A
  rw [← hell_sq hP hS] at h
  have h2 : ∑ x ∈ A, P x - ∑ x ∈ A, S x ≤ √2 * hell P S := by
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg 2) (hell_nonneg P S))
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; exact h
  have h3 : √2 * hell P S ≤ √2 * ε := mul_le_mul_of_nonneg_left hε (Real.sqrt_nonneg 2)
  linarith

/-- Proposition 18, the identity: the gain from pooling is half the mean squared disagreement. -/
theorem pooling_identity (w e : ι → ℝ) (h1 : ∑ i, w i = 1) :
    ∑ i, w i * e i ^ 2 - (∑ i, w i * e i) ^ 2 = 1 / 2 * ∑ i, ∑ j, w i * w j * (e i - e j) ^ 2 := by
  have h : ∀ i j, w i * w j * (e i - e j) ^ 2
      = (w i * e i ^ 2) * w j - 2 * ((w i * e i) * (w j * e j)) + w i * (w j * e j ^ 2) := fun i j => by ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, h1]
  ring

/-- Proposition 18: the gain from averaging forecasts is at most the mean pairwise Hellinger distance. -/
theorem pooling_bound [DecidableEq κ] {w : ι → ℝ} (hw : IsLaw w) {M : ι → κ → ℝ} (hM : ∀ i, IsLaw (M i))
    (A : Finset κ) (t : ℝ) :
    0 ≤ ∑ i, w i * (∑ x ∈ A, M i x - t) ^ 2 - (∑ i, w i * (∑ x ∈ A, M i x - t)) ^ 2 ∧
    ∑ i, w i * (∑ x ∈ A, M i x - t) ^ 2 - (∑ i, w i * (∑ x ∈ A, M i x - t)) ^ 2
      ≤ diversity (fun i j => hell (M i) (M j)) w := by
  rw [pooling_identity w _ hw.sum_one]
  have hww : ∀ i j, 0 ≤ w i * w j := fun i j => mul_nonneg (hw.nonneg i) (hw.nonneg j)
  constructor
  · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (hww i j) (sq_nonneg _))
  · unfold diversity
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := event_sq_le (hM i) (hM j) A
    have h2 : hellSq (M i) (M j) ≤ hell (M i) (M j) := by
      rw [← hell_sq (hM i) (hM j)]
      nlinarith [hell_nonneg (M i) (M j), hell_le_one (M i) (M j)]
    have h3 : (∑ x ∈ A, M i x - t - (∑ x ∈ A, M j x - t)) ^ 2 ≤ 2 * hell (M i) (M j) := by
      have : ∑ x ∈ A, M i x - t - (∑ x ∈ A, M j x - t) = ∑ x ∈ A, M i x - ∑ x ∈ A, M j x := by ring
      rw [this]; linarith
    nlinarith [mul_le_mul_of_nonneg_left h3 (hww i j)]

/-- Two laws on three outcomes that agree on outcome `0` and lie at any chosen distance. -/
def lawA (s : ℝ) : Fin 3 → ℝ := ![s, 1 - s, 0]
def lawB (s c : ℝ) : Fin 3 → ℝ := ![s, (1 - s) * c ^ 2, (1 - s) * (1 - c ^ 2)]

theorem lawA_isLaw {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : IsLaw (lawA s) where
  nonneg i := by fin_cases i <;> simp [lawA] <;> linarith
  sum_one := by simp [lawA, Fin.sum_univ_three]

theorem lawB_isLaw {s c : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : IsLaw (lawB s c) where
  nonneg i := by
    have hc : c ^ 2 ≤ 1 := by nlinarith
    fin_cases i
    · simpa [lawB] using h0
    · simpa [lawB] using mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg c)
    · simpa [lawB] using mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hc)
  sum_one := by simp [lawB, Fin.sum_univ_three]; ring

theorem hellSq_AB {s c : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hc0 : 0 ≤ c) :
    hellSq (lawA s) (lawB s c) = (1 - s) * (1 - c) := by
  have e1 : √(s * s) = s := Real.sqrt_mul_self h0
  have e2 : √((1 - s) * ((1 - s) * c ^ 2)) = (1 - s) * c := by
    rw [show (1 - s) * ((1 - s) * c ^ 2) = ((1 - s) * c) ^ 2 by ring]
    exact Real.sqrt_sq (mul_nonneg (sub_nonneg.mpr h1) hc0)
  have e3 : affinity (lawA s) (lawB s c) = √(s * s) + √((1 - s) * ((1 - s) * c ^ 2)) := by
    unfold affinity
    rw [Fin.sum_univ_three]
    simp [lawA, lawB]
  unfold hellSq
  rw [e3, e1, e2]; ring

/-- Core of Proposition 17: every distance up to `√(1 - s)` occurs between two models that both give the
event probability `s`. The truth may be either model, so coverage is perfect and the risk is `s` throughout.
No bound on the event probability can therefore improve with diversity. -/
theorem same_risk_any_distance {s h : ℝ} (h0 : 0 < s) (h1 : s < 1) (hh0 : 0 ≤ h) (hh1 : h ^ 2 ≤ 1 - s) :
    ∃ P Q : Fin 3 → ℝ, IsLaw P ∧ IsLaw Q ∧ P 0 = s ∧ Q 0 = s ∧ hell P Q = h := by
  have hs : 0 < 1 - s := by linarith
  have hq : h ^ 2 / (1 - s) ≤ 1 := (div_le_one hs).mpr hh1
  have hq0 : 0 ≤ h ^ 2 / (1 - s) := by positivity
  refine ⟨lawA s, lawB s (1 - h ^ 2 / (1 - s)), lawA_isLaw h0.le h1.le,
    lawB_isLaw h0.le h1.le (by linarith) (by linarith), rfl, rfl, ?_⟩
  unfold hell
  rw [hellSq_AB h0.le h1.le (by linarith)]
  have : (1 - s) * (1 - (1 - h ^ 2 / (1 - s))) = h ^ 2 := by field_simp; ring
  rw [this, Real.sqrt_sq hh0]

/-- The joint bound the reviews ask for ("diversity at least `d` and full coverage give a loss probability of at
most `L < 1`") is false for every `L < 1`, for some positive `d`. -/
theorem no_joint_loss_bound (L : ℝ) (hL0 : 0 < L) (hL : L < 1) :
    ∃ d > 0, ∃ P Q : Fin 3 → ℝ, IsLaw P ∧ IsLaw Q ∧ hell P Q = d ∧ L < P 0 := by
  have hs : (0:ℝ) < 1 - (1 + L) / 2 := by linarith
  obtain ⟨P, Q, hP, hQ, hp, _, hd⟩ := same_risk_any_distance (s := (1 + L) / 2) (h := √(1 - (1 + L) / 2))
    (by linarith) (by linarith) (Real.sqrt_nonneg _) (Real.sq_sqrt hs.le).le
  exact ⟨_, Real.sqrt_pos.mpr hs, P, Q, hP, hQ, hd, by rw [hp]; linarith⟩

/-- A review bounds the probability of an event by its probability under the pooled forecast. That is false. -/
theorem pooled_forecast_is_no_bound :
    ∃ P M : Fin 2 → ℝ, IsLaw P ∧ IsLaw M ∧ M 0 < P 0 :=
  ⟨![1, 0], ![1 / 2, 1 / 2], ⟨fun i => by fin_cases i <;> simp, by simp⟩,
    ⟨fun i => by fin_cases i <;> simp, by simp [Fin.sum_univ_two]; norm_num⟩, by norm_num⟩

/-- Theorem 16, inequality: sharp upper envelope for an event in a Hellinger ball, for the two-point laws. -/
theorem sharp_envelope {q s ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (h : 1 - ε ^ 2 ≤ √q * √s + √(1 - q) * √(1 - s)) :
    q ≤ Real.sin (min (Real.pi / 2) (Real.arcsin √s + Real.arccos (1 - ε ^ 2))) ^ 2 := by
  have hrt : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.sin (Real.arcsin √x) = √x ∧ Real.cos (Real.arcsin √x) = √(1 - x) := by
    intro x hx0 hx1
    have a : √x ≤ 1 := by rw [Real.sqrt_le_one_iff]; exact hx1
    refine ⟨Real.sin_arcsin (by linarith [Real.sqrt_nonneg x]) a, ?_⟩
    rw [Real.cos_arcsin, Real.sq_sqrt hx0]
  obtain ⟨sq, cq⟩ := hrt q hq0 hq1
  obtain ⟨ss, cs⟩ := hrt s hs0 hs1
  set θ := Real.arcsin √q
  set φ := Real.arcsin √s
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  have hφ0 : 0 ≤ φ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  have hθ1 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hle : θ ≤ φ + Real.arccos (1 - ε ^ 2) := by
    by_cases hc : θ ≤ φ
    · linarith [Real.arccos_nonneg (1 - ε ^ 2)]
    · push_neg at hc
      have hcos : 1 - ε ^ 2 ≤ Real.cos (θ - φ) := by
        rw [Real.cos_sub, sq, cq, ss, cs]; linarith
      have := Real.arccos_le_arccos hcos
      rw [Real.arccos_cos (by linarith) (by linarith [Real.pi_pos])] at this
      linarith
  have hmin : θ ≤ min (Real.pi / 2) (φ + Real.arccos (1 - ε ^ 2)) := le_min hθ1 hle
  have hsin : Real.sin θ ≤ Real.sin (min (Real.pi / 2) (φ + Real.arccos (1 - ε ^ 2))) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (min_le_left _ _) hmin
  calc q = Real.sin θ ^ 2 := by rw [sq, Real.sq_sqrt hq0]
    _ ≤ _ := pow_le_pow_left₀ (by rw [sq]; exact Real.sqrt_nonneg _) hsin 2

/-- Merging outcomes into an event and its complement cannot reduce the affinity (first step of Theorem 16). -/
theorem coarse_affinity [DecidableEq κ] {P S : κ → ℝ} (hP : IsLaw P) (hS : IsLaw S) (A : Finset κ) :
    affinity P S ≤ √(∑ x ∈ A, P x) * √(∑ x ∈ A, S x) + √(1 - ∑ x ∈ A, P x) * √(1 - ∑ x ∈ A, S x) := by
  have hc : ∀ {R : κ → ℝ}, IsLaw R → 1 - ∑ x ∈ A, R x = ∑ x ∈ Aᶜ, R x := fun {R} hR => by
    have := Finset.sum_add_sum_compl A R
    rw [hR.sum_one] at this; linarith
  rw [hc hP, hc hS]
  unfold affinity
  simp only [Real.sqrt_mul (hP.nonneg _)]
  rw [← Finset.sum_add_sum_compl A]
  exact add_le_add (Real.sum_sqrt_mul_sqrt_le A hP.nonneg hS.nonneg) (Real.sum_sqrt_mul_sqrt_le Aᶜ hP.nonneg hS.nonneg)

/-- Theorem 16 for laws on any finite set. -/
theorem event_envelope [DecidableEq κ] {P S : κ → ℝ} (hP : IsLaw P) (hS : IsLaw S) (A : Finset κ) {ε : ℝ}
    (h : hell P S ≤ ε) : ∑ x ∈ A, P x
      ≤ Real.sin (min (Real.pi / 2) (Real.arcsin √(∑ x ∈ A, S x) + Real.arccos (1 - ε ^ 2))) ^ 2 := by
  have hb : ∀ {R : κ → ℝ}, IsLaw R → 0 ≤ ∑ x ∈ A, R x ∧ ∑ x ∈ A, R x ≤ 1 := fun {R} hR =>
    ⟨Finset.sum_nonneg fun x _ => hR.nonneg x, by
      rw [← hR.sum_one]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun x _ _ => hR.nonneg x⟩
  refine sharp_envelope (hb hP).1 (hb hP).2 (hb hS).1 (hb hS).2 (le_trans ?_ (coarse_affinity hP hS A))
  have h2 : hell P S ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (hell_nonneg P S) h 2
  rw [hell_sq hP hS] at h2
  unfold hellSq at h2; linarith

end Landscapes
