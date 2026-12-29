import Landscapes.Feedback

/-! Theorem 14 and its general form: the nonlinear step from the linear conditions to local stability or instability. -/

open Filter Topology

namespace Landscapes

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Lyapunov stability together with convergence of nearby orbits. -/
def LocallyStable (f : E → E) (x₀ : E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, ‖x - x₀‖ < δ → (∀ n, ‖f^[n] x - x₀‖ < ε) ∧ Tendsto (fun n => f^[n] x) atTop (𝓝 x₀)

/-- Points as close as one likes leave a fixed neighbourhood. -/
def LocallyUnstable (f : E → E) (x₀ : E) : Prop :=
  ∃ ρ > 0, ∀ δ > 0, ∃ x, ‖x - x₀‖ < δ ∧ ∃ n, ρ ≤ ‖f^[n] x - x₀‖

/-- Linearisation error. -/
theorem linear_error {g : E → E} {L : E →L[ℝ] E} {x₀ : E} (h : HasFDerivAt g L x₀) (hx : g x₀ = x₀) {c : ℝ} (hc : 0 < c) :
    ∃ ρ > 0, ∀ x, ‖x - x₀‖ < ρ → ‖g x - x₀ - L (x - x₀)‖ ≤ c * ‖x - x₀‖ := by
  have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp h).def hc
  obtain ⟨ρ, hρ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  refine ⟨ρ, hρ, fun x hxρ => ?_⟩
  have := h2 (show dist (x - x₀) 0 < ρ by rwa [dist_zero_right])
  rwa [hx, add_sub_cancel] at this

/-- The coefficients in `Jⁿ⁺¹ = aₙ₊₁ J - Δ aₙ`. -/
def coef (T Δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n + 2 => T * coef T Δ (n + 1) - Δ * coef T Δ n

theorem coef_tendsto {T Δ : ℝ} (h1 : 0 < 1 - T + Δ) (h2 : 0 < 1 + T + Δ) (h3 : Δ < 1) :
    Tendsto (coef T Δ) atTop (𝓝 0) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((T:ℂ) ^ 2 - 4 * Δ) (n := 2) (by norm_num)
  have hsum : (T + w) / 2 + (T - w) / 2 = (T:ℂ) := by ring
  have hprod : (T + w) / 2 * ((T - w) / 2) = (Δ:ℂ) := by linear_combination (-1 / 4 : ℂ) * hw
  set a := ((T:ℂ) + w) / 2
  set b := ((T:ℂ) - w) / 2
  have hroot : ∀ z : ℂ, z ^ 2 - (T:ℂ) * z + (Δ:ℂ) = 0 → ‖z‖ < 1 := fun z hz => by
    have h := roots_inside h1 h2 h3 z hz
    have e : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg z]
  have ha : ‖a‖ < 1 := hroot a (by rw [← hsum, ← hprod]; ring)
  have hb : ‖b‖ < 1 := hroot b (by rw [← hsum, ← hprod]; ring)
  have hstep : ∀ n, (coef T Δ (n + 1) : ℂ) - a * coef T Δ n = b ^ n := by
    intro n
    induction n with
    | zero => simp [coef]
    | succ n ih =>
      have : (coef T Δ (n + 1 + 1) : ℂ) = T * coef T Δ (n + 1) - Δ * coef T Δ n := by
        show ((T * coef T Δ (n + 1) - Δ * coef T Δ n : ℝ) : ℂ) = _
        push_cast; ring
      rw [this, ← hsum, ← hprod, pow_succ, ← ih]; ring
  set r := max ‖a‖ ‖b‖
  have hr0 : 0 ≤ r := le_max_of_le_left (norm_nonneg a)
  have hr1 : r < 1 := max_lt ha hb
  have hbound : ∀ n, ‖(coef T Δ (n + 1) : ℂ)‖ ≤ (n + 1) * r ^ n := by
    intro n
    induction n with
    | zero => simp [coef]
    | succ n ih =>
      have e : (coef T Δ (n + 1 + 1) : ℂ) = a * coef T Δ (n + 1) + b ^ (n + 1) := by rw [← hstep (n + 1)]; ring
      rw [e]
      calc ‖a * (coef T Δ (n + 1) : ℂ) + b ^ (n + 1)‖ ≤ ‖a‖ * ‖(coef T Δ (n + 1) : ℂ)‖ + ‖b‖ ^ (n + 1) := by
            refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_mul, norm_pow]
        _ ≤ r * ((n + 1) * r ^ n) + r ^ (n + 1) :=
            add_le_add (mul_le_mul (le_max_left _ _) ih (norm_nonneg _) hr0)
              (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
        _ = ((n + 1 : ℕ) + 1) * r ^ (n + 1) := by push_cast; ring
  rw [← tendsto_add_atTop_iff_nat 1]
  have hlim : Tendsto (fun n : ℕ => ((n:ℝ) + 1) * r ^ n) atTop (𝓝 0) := by
    have := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).add (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    simp only [add_zero] at this
    exact this.congr fun n => by ring
  refine squeeze_zero_norm (fun n => ?_) hlim
  have := hbound n
  rwa [Complex.norm_real] at this

theorem power_formula {J : E →L[ℝ] E} {T Δ : ℝ} (hJ : J * J = T • J - Δ • (1 : E →L[ℝ] E)) (n : ℕ) :
    J ^ (n + 1) = coef T Δ (n + 1) • J - (Δ * coef T Δ n) • (1 : E →L[ℝ] E) := by
  induction n with
  | zero => simp [coef]
  | succ n ih =>
    apply ContinuousLinearMap.ext
    intro z
    have h2 : J (J z) = T • J z - Δ • z := by
      have := congrArg (fun L : E →L[ℝ] E => L z) hJ
      simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply] using this
    have h1 : (J ^ (n + 1)) (J z) = coef T Δ (n + 1) • J (J z) - (Δ * coef T Δ n) • J z := by
      rw [ih]
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    have h3 : coef T Δ (n + 1 + 1) = T * coef T Δ (n + 1) - Δ * coef T Δ n := rfl
    rw [pow_succ, ContinuousLinearMap.mul_apply, h1, h2, h3]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    module

/-- If the derivative at a fixed point satisfies `J² = T J - Δ` and the Schur conditions hold, the fixed point is
locally asymptotically stable. -/
theorem stable_of_schur {f : E → E} {J : E →L[ℝ] E} {x₀ : E} (hf : HasFDerivAt f J x₀) (hx : f x₀ = x₀) {T Δ : ℝ}
    (hJ : J * J = T • J - Δ • (1 : E →L[ℝ] E)) (h1 : 0 < 1 - T + Δ) (h2 : 0 < 1 + T + Δ) (h3 : Δ < 1) :
    LocallyStable f x₀ := by
  have hc := coef_tendsto h1 h2 h3
  have hpow : Tendsto (fun n => J ^ (n + 1)) atTop (𝓝 0) := by
    simp only [power_formula hJ]
    have a := ((tendsto_add_atTop_iff_nat 1).mpr hc).smul_const J
    have b := (hc.const_mul Δ).smul_const (1 : E →L[ℝ] E)
    simpa using a.sub b
  obtain ⟨m, hm⟩ := ((tendsto_zero_iff_norm_tendsto_zero.mp hpow).eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))).exists
  set N := m + 1
  have hfix : ∀ k, f^[k] x₀ = x₀ := fun k => Function.iterate_fixed hx k
  have hit : ∀ k, HasFDerivAt f^[k] (J ^ k) x₀ := fun k => hf.iterate hx k
  -- a common neighbourhood and constant for the first `N` iterates
  have hK : ∀ M : ℕ, ∃ ρ > 0, ∃ C ≥ 1, ∀ k < M, ∀ x, ‖x - x₀‖ < ρ → ‖f^[k] x - x₀‖ ≤ C * ‖x - x₀‖ := by
    intro M
    induction M with
    | zero => exact ⟨1, one_pos, 1, le_rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ M ih =>
      obtain ⟨ρ, hρ, C, hC, h⟩ := ih
      obtain ⟨ρ', hρ', h'⟩ := linear_error (hit M) (hfix M) one_pos
      refine ⟨min ρ ρ', lt_min hρ hρ', max C (‖J ^ M‖ + 1), le_max_of_le_left hC, fun k hk x hxx => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact (h k hk x (hxx.trans_le (min_le_left _ _))).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
      · have e1 := h' x (hxx.trans_le (min_le_right _ _))
        have e2 := (J ^ k).le_opNorm (x - x₀)
        have e3 := norm_add_le (f^[k] x - x₀ - (J ^ k) (x - x₀)) ((J ^ k) (x - x₀))
        rw [sub_add_cancel] at e3
        have e4 : ‖f^[k] x - x₀‖ ≤ (‖J ^ k‖ + 1) * ‖x - x₀‖ := by linarith
        exact e4.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨ρ₁, hρ₁, C, hC, hk⟩ := hK N
  obtain ⟨ρ₂, hρ₂, hN⟩ := linear_error (hit N) (hfix N) (show (0:ℝ) < 1 / 4 by norm_num)
  have hcontr : ∀ x, ‖x - x₀‖ < ρ₂ → ‖f^[N] x - x₀‖ ≤ 3 / 4 * ‖x - x₀‖ := by
    intro x hxx
    have e1 := hN x hxx
    have e2 := (J ^ N).le_opNorm (x - x₀)
    have e3 := norm_add_le (f^[N] x - x₀ - (J ^ N) (x - x₀)) ((J ^ N) (x - x₀))
    rw [sub_add_cancel] at e3
    have e4 : ‖J ^ N‖ * ‖x - x₀‖ ≤ 1 / 2 * ‖x - x₀‖ := mul_le_mul_of_nonneg_right hm.le (norm_nonneg _)
    linarith
  have hq : ∀ x, ‖x - x₀‖ < ρ₂ → ∀ q, ‖(f^[N])^[q] x - x₀‖ ≤ (3 / 4) ^ q * ‖x - x₀‖ := by
    intro x hxx q
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Function.iterate_succ_apply']
      have hle : (3 / 4 : ℝ) ^ q * ‖x - x₀‖ ≤ ‖x - x₀‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
      have := hcontr _ ((ih.trans hle).trans_lt hxx)
      calc _ ≤ 3 / 4 * ‖(f^[N])^[q] x - x₀‖ := this
        _ ≤ 3 / 4 * ((3 / 4) ^ q * ‖x - x₀‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by rw [pow_succ]; ring
  have hall : ∀ x, ‖x - x₀‖ < min ρ₁ ρ₂ → ∀ n, ‖f^[n] x - x₀‖ ≤ C * ((3 / 4) ^ (n / N) * ‖x - x₀‖) := by
    intro x hxx n
    have e : f^[n] x = f^[n % N] ((f^[N])^[n / N] x) := by
      rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.mod_add_div]
    have hb := hq x (hxx.trans_le (min_le_right _ _)) (n / N)
    have hle : (3 / 4 : ℝ) ^ (n / N) * ‖x - x₀‖ ≤ ‖x - x₀‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    rw [e]
    exact (hk _ (Nat.mod_lt _ (Nat.succ_pos m)) _ ((hb.trans hle).trans_lt (hxx.trans_le (min_le_left _ _)))).trans
      (mul_le_mul_of_nonneg_left hb (by linarith))
  intro ε hε
  refine ⟨min (min ρ₁ ρ₂) (ε / C), lt_min (lt_min hρ₁ hρ₂) (by positivity), fun x hxx => ⟨fun n => ?_, ?_⟩⟩
  · have a := hall x (hxx.trans_le (min_le_left _ _)) n
    have b := hxx.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at b
    have c : (3 / 4 : ℝ) ^ (n / N) * ‖x - x₀‖ ≤ ‖x - x₀‖ :=
      mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
    have d := mul_le_mul_of_nonneg_left c (show 0 ≤ C by linarith)
    linarith
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (hall x (hxx.trans_le (min_le_left _ _))) ?_
    have hd : Tendsto (fun n : ℕ => n / N) atTop atTop := Nat.tendsto_div_const_atTop (Nat.succ_ne_zero m)
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 3 / 4 by norm_num) (by norm_num)).comp hd
    have := (hp.mul_const ‖x - x₀‖).const_mul C
    simpa using this

/-- An escape function forces every orbit that starts where it is positive to leave the ball. -/
theorem escapes {f : E → E} {x₀ : E} {V : E → ℝ} {C ρ r : ℝ} (hC : 0 ≤ C) (hV : ∀ z, V z ≤ C * ‖z‖) (hr : 1 < r)
    (h : ∀ x, ‖x - x₀‖ < ρ → 0 < V (x - x₀) → r * V (x - x₀) ≤ V (f x - x₀)) {x : E} (hx : 0 < V (x - x₀)) :
    ∃ n, ρ ≤ ‖f^[n] x - x₀‖ := by
  by_contra hcon
  push_neg at hcon
  have hgrow : ∀ n, r ^ n * V (x - x₀) ≤ V (f^[n] x - x₀) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hpos : 0 < V (f^[n] x - x₀) := (mul_pos (pow_pos (by linarith) n) hx).trans_le ih
      calc r ^ (n + 1) * V (x - x₀) = r * (r ^ n * V (x - x₀)) := by ring
        _ ≤ r * V (f^[n] x - x₀) := mul_le_mul_of_nonneg_left ih (by linarith)
        _ ≤ _ := h _ (hcon n) hpos
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C * ρ / V (x - x₀)) hr
  rw [div_lt_iff₀ hx] at hn
  have := mul_le_mul_of_nonneg_left (hcon n).le hC
  linarith [hgrow n, hV (f^[n] x - x₀)]

/-- Instability from an escape function that is positively homogeneous. -/
theorem unstable_of_escape {f : E → E} {x₀ : E} {V : E → ℝ} {C ρ r : ℝ} (hC : 0 ≤ C) (hV : ∀ z, V z ≤ C * ‖z‖)
    (hr : 1 < r) (hρ : 0 < ρ) (h : ∀ x, ‖x - x₀‖ < ρ → 0 < V (x - x₀) → r * V (x - x₀) ≤ V (f x - x₀))
    (hom : ∀ (t : ℝ) z, 0 < t → V (t • z) = t * V z) {z₀ : E} (hz : 0 < V z₀) : LocallyUnstable f x₀ := by
  refine ⟨ρ, hρ, fun δ hδ => ⟨x₀ + (δ / (2 * (‖z₀‖ + 1))) • z₀, ?_, ?_⟩⟩
  · have hn := norm_nonneg z₀
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith
  · refine escapes hC hV hr h ?_
    rw [add_sub_cancel_left, hom _ _ (by positivity)]
    exact mul_pos (by positivity) hz

end General

/-- The linear map with rows `(a, b)` and `(c, d)`. -/
noncomputable def planar (a b c d : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem planar_apply (a b c d : ℝ) (z : ℝ × ℝ) : planar a b c d z = (a * z.1 + b * z.2, c * z.1 + d * z.2) := by
  simp [planar]

theorem planar_cayley (a b c d : ℝ) :
    planar a b c d * planar a b c d = (a + d) • planar a b c d - (a * d - b * c) • (1 : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
  apply ContinuousLinearMap.ext
  intro z
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, planar_apply]
  ext <;> simp <;> ring

/-- A left eigenvector of the planar map, as a functional. -/
noncomputable def leftEig (l : ℂ) (b d : ℝ) (z : ℝ × ℝ) : ℂ := (l - d) * z.1 + b * z.2

theorem leftEig_planar {l : ℂ} {a b c d : ℝ} (hl : l ^ 2 - ((a + d : ℝ) : ℂ) * l + ((a * d - b * c : ℝ) : ℂ) = 0) (z : ℝ × ℝ) :
    leftEig l b d (planar a b c d z) = l * leftEig l b d z := by
  rw [planar_apply]
  unfold leftEig
  push_cast at hl ⊢
  linear_combination (-(z.1 : ℂ)) * hl

theorem leftEig_add (l : ℂ) (b d : ℝ) (z w : ℝ × ℝ) : leftEig l b d (z + w) = leftEig l b d z + leftEig l b d w := by
  unfold leftEig; simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring

theorem leftEig_smul (l : ℂ) (b d t : ℝ) (z : ℝ × ℝ) : leftEig l b d (t • z) = t * leftEig l b d z := by
  unfold leftEig; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; push_cast; ring

theorem leftEig_le (l : ℂ) (b d : ℝ) (z : ℝ × ℝ) : ‖leftEig l b d z‖ ≤ (‖l - d‖ + |b|) * ‖z‖ := by
  unfold leftEig
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _))

/-- Change of the functional over one step of the nonlinear map. -/
theorem leftEig_step {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {l : ℂ} {a b c d e : ℝ}
    (hl : l ^ 2 - ((a + d : ℝ) : ℂ) * l + ((a * d - b * c : ℝ) : ℂ) = 0) {x : ℝ × ℝ}
    (h : ‖f x - x₀ - planar a b c d (x - x₀)‖ ≤ e * ‖x - x₀‖) :
    |‖leftEig l b d (f x - x₀)‖ - ‖l‖ * ‖leftEig l b d (x - x₀)‖| ≤ (‖l - d‖ + |b|) * (e * ‖x - x₀‖) := by
  rw [← norm_mul, ← leftEig_planar hl]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have : leftEig l b d (f x - x₀) - leftEig l b d (planar a b c d (x - x₀))
      = leftEig l b d (f x - x₀ - planar a b c d (x - x₀)) := by
    rw [sub_eq_iff_eq_add, ← leftEig_add, sub_add_cancel]
  rw [this]
  exact (leftEig_le _ _ _ _).trans (mul_le_mul_of_nonneg_left h (by positivity))

theorem shrink {C K q x y : ℝ} (hC : 0 < C) (hK : 0 < K) (hq : 0 ≤ q) (h : x ≤ K * y) :
    C * (q / (2 * (C * K)) * x) ≤ q / 2 * y := by
  have e : C * (q / (2 * (C * K)) * x) = q / (2 * K) * x := by field_simp
  have e2 : q / (2 * K) * (K * y) = q / 2 * y := by field_simp
  rw [e, ← e2]
  exact mul_le_mul_of_nonneg_left h (div_nonneg hq (by positivity))

theorem saddle_step {p m q F G F' G' c₁ c₂ e : ℝ} (h1 : p * F - c₁ * e ≤ F') (h2 : G' ≤ q * G + c₂ * e)
    (h3 : (c₁ + c₂) * e ≤ (p - m) / 2 * (F + G)) (h4 : q * G ≤ m * G) : (p + m) / 2 * (F - G) ≤ F' - G' := by
  linarith

/-- Instability when the determinant exceeds one and `T² < 4Δ`, so that the roots are a nonreal pair. -/
theorem unstable_of_det {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {a b c d : ℝ} (hf : HasFDerivAt f (planar a b c d) x₀)
    (hx : f x₀ = x₀) (hb : b ≠ 0) (hdet : 1 < a * d - b * c) (hdisc : (a + d) ^ 2 < 4 * (a * d - b * c)) :
    LocallyUnstable f x₀ := by
  set T := a + d with hT
  set Δ := a * d - b * c with hΔ
  set w := √(4 * Δ - T ^ 2) with hw
  have hw0 : 0 < w := Real.sqrt_pos.mpr (by linarith)
  have hw2 : w ^ 2 = 4 * Δ - T ^ 2 := Real.sq_sqrt (by linarith)
  let l : ℂ := ⟨T / 2, w / 2⟩
  have hl : l ^ 2 - (T : ℂ) * l + (Δ : ℂ) = 0 := by
    apply Complex.ext
    · simp only [l, pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re]
      nlinarith
    · simp only [l, pow_two, Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_im]
      ring
  have hn : ‖l‖ ^ 2 = Δ := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp only [l]; nlinarith
  have hl1 : 1 < ‖l‖ := by nlinarith [norm_nonneg l]
  set C := ‖l - d‖ + |b| with hC
  have hC0 : 0 < C := by have := abs_pos.mpr hb; positivity
  -- the functional controls the norm
  set K := 2 / w + (1 + ‖l - d‖ * (2 / w)) / |b| with hK
  have hK0 : 0 < K := by have := abs_pos.mpr hb; positivity
  have hinv : ∀ z, ‖z‖ ≤ K * ‖leftEig l b d z‖ := by
    intro z
    have him : (leftEig l b d z).im = w / 2 * z.1 := by simp [leftEig, l]
    have h1 : ‖z.1‖ ≤ 2 / w * ‖leftEig l b d z‖ := by
      have := Complex.abs_im_le_norm (leftEig l b d z)
      rw [him, abs_mul, abs_of_pos (by positivity)] at this
      rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hw0]; linarith
    have h2 : ‖z.2‖ ≤ (1 + ‖l - d‖ * (2 / w)) / |b| * ‖leftEig l b d z‖ := by
      have e : (b : ℂ) * z.2 = leftEig l b d z - (l - d) * z.1 := by unfold leftEig; ring
      have e2 : |b| * ‖z.2‖ ≤ ‖leftEig l b d z‖ + ‖l - d‖ * ‖z.1‖ := by
        have := norm_sub_le (leftEig l b d z) ((l - d) * z.1)
        rwa [← e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs b] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr hb)]
      have := mul_le_mul_of_nonneg_left h1 (norm_nonneg (l - (d:ℂ)))
      nlinarith
    have hz := norm_nonneg (leftEig l b d z)
    rw [Prod.norm_def, hK, add_mul]
    have p1 : 0 ≤ 2 / w * ‖leftEig l b d z‖ := by positivity
    have p2 : 0 ≤ (1 + ‖l - d‖ * (2 / w)) / |b| * ‖leftEig l b d z‖ := by positivity
    exact max_le (by linarith) (by linarith)
  obtain ⟨ρ, hρ, herr⟩ := linear_error hf hx (c := (‖l‖ - 1) / (2 * (C * K))) (by have := mul_pos hC0 hK0; apply div_pos <;> linarith)
  refine unstable_of_escape (V := fun z => ‖leftEig l b d z‖) (C := C) (ρ := ρ) (r := (‖l‖ + 1) / 2) hC0.le (leftEig_le l b d)
    (by linarith) hρ (fun x hxρ _ => ?_) (fun t z ht => by
      show ‖leftEig l b d (t • z)‖ = t * ‖leftEig l b d z‖
      rw [leftEig_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht])
    (z₀ := (0, 1)) (by simp [leftEig, hb])
  have h := (abs_le.mp (leftEig_step hl (herr x hxρ))).1
  have h2 := hinv (x - x₀)
  have h3 := shrink hC0 hK0 (show 0 ≤ ‖l‖ - 1 by linarith) h2
  show (‖l‖ + 1) / 2 * ‖leftEig l b d (x - x₀)‖ ≤ ‖leftEig l b d (f x - x₀)‖
  linarith

set_option maxHeartbeats 1000000 in
/-- Instability when the characteristic polynomial is negative at one and the trace is positive: a saddle. -/
theorem unstable_of_saddle {f : ℝ × ℝ → ℝ × ℝ} {x₀ : ℝ × ℝ} {a b c d : ℝ} (hf : HasFDerivAt f (planar a b c d) x₀)
    (hx : f x₀ = x₀) (hb : b ≠ 0) (htr : 0 < a + d) (hneg : 1 - (a + d) + (a * d - b * c) < 0) :
    LocallyUnstable f x₀ := by
  set T := a + d with hT
  set Δ := a * d - b * c with hΔ
  have hD : (T - 2) ^ 2 < T ^ 2 - 4 * Δ := by nlinarith
  set w := √(T ^ 2 - 4 * Δ) with hw
  have hD0 : 0 < T ^ 2 - 4 * Δ := lt_of_le_of_lt (sq_nonneg _) hD
  have hw0 : 0 < w := Real.sqrt_pos.mpr hD0
  have hw2 : w ^ 2 = T ^ 2 - 4 * Δ := Real.sq_sqrt hD0.le
  have hwT : |T - 2| < w := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hD
  have hwT' := abs_lt.mp hwT
  set p := (T + w) / 2 with hp
  set q := (T - w) / 2 with hq
  have hp1 : 1 < p := by rw [hp]; linarith [hwT'.1]
  have hq1 : q < 1 := by rw [hq]; linarith [hwT'.2]
  have hroot : ∀ y : ℝ, y ^ 2 - T * y + Δ = 0 → (y:ℂ) ^ 2 - (T : ℂ) * y + (Δ : ℂ) = 0 := fun y hy => by exact_mod_cast hy
  have hpr := hroot p (by rw [hp]; nlinarith)
  have hqr := hroot q (by rw [hq]; nlinarith)
  have hnp : ‖(p:ℂ)‖ = p := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hnq : ‖(q:ℂ)‖ = |q| := by rw [Complex.norm_real, Real.norm_eq_abs]
  set m := max 1 |q| with hm
  have hmp : m < p := max_lt hp1 (abs_lt.mpr ⟨by rw [hp, hq]; linarith, by linarith⟩)
  have hqm : |q| ≤ m := le_max_right _ _
  have hm1 : 1 ≤ m := le_max_left _ _
  set F : ℝ × ℝ → ℝ := fun z => ‖leftEig p b d z‖
  set G : ℝ × ℝ → ℝ := fun z => ‖leftEig q b d z‖
  have hb' := abs_pos.mpr hb
  set C := (‖(p:ℂ) - d‖ + |b|) + (‖(q:ℂ) - d‖ + |b|) with hC
  have hC0 : 0 < C := by positivity
  set K := 1 / w + (1 + ‖(p:ℂ) - d‖ * (1 / w)) / |b| with hK
  have hK0 : 0 < K := by positivity
  have hinv : ∀ z, ‖z‖ ≤ K * (F z + G z) := by
    intro z
    have hF : 0 ≤ F z := norm_nonneg _
    have hG : 0 ≤ G z := norm_nonneg _
    have h1 : ‖z.1‖ ≤ 1 / w * (F z + G z) := by
      have e : ((w * z.1 : ℝ) : ℂ) = leftEig p b d z - leftEig q b d z := by
        unfold leftEig; rw [hp, hq]; push_cast; ring
      have := norm_sub_le (leftEig p b d z) (leftEig q b d z)
      rw [← e, Complex.norm_real, norm_mul, Real.norm_eq_abs w, abs_of_pos hw0] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ hw0]; linarith
    have h2 : ‖z.2‖ ≤ (1 + ‖(p:ℂ) - d‖ * (1 / w)) / |b| * (F z + G z) := by
      have e : (b : ℂ) * z.2 = leftEig p b d z - (p - d) * z.1 := by unfold leftEig; ring
      have e2 : |b| * ‖z.2‖ ≤ F z + ‖(p:ℂ) - d‖ * ‖z.1‖ := by
        have := norm_sub_le (leftEig p b d z) (((p:ℂ) - d) * z.1)
        rwa [← e, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs b] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ hb']
      have := mul_le_mul_of_nonneg_left h1 (norm_nonneg ((p:ℂ) - d))
      nlinarith
    have p1 : 0 ≤ 1 / w * (F z + G z) := by positivity
    have p2 : 0 ≤ (1 + ‖(p:ℂ) - d‖ * (1 / w)) / |b| * (F z + G z) := by positivity
    rw [Prod.norm_def, hK, add_mul]
    exact max_le (by linarith) (by linarith)
  obtain ⟨ρ, hρ, herr⟩ := linear_error hf hx (c := (p - m) / (2 * (C * K))) (by have := mul_pos hC0 hK0; apply div_pos <;> linarith)
  refine unstable_of_escape (V := fun z => F z - G z) (C := C) (ρ := ρ) (r := (p + m) / 2) hC0.le (fun z => ?_)
    (by linarith) hρ (fun x hxρ hpos => ?_) (fun t z ht => ?_) (z₀ := ((1:ℝ), (d - q) / b)) ?_
  · have h1 : F z ≤ (‖(p:ℂ) - d‖ + |b|) * ‖z‖ := leftEig_le _ _ _ _
    have h2 : 0 ≤ G z := norm_nonneg _
    have h3 : 0 ≤ (‖(q:ℂ) - d‖ + |b|) * ‖z‖ := by positivity
    rw [hC, add_mul]; linarith
  · have hp' := (abs_le.mp (leftEig_step hpr (herr x hxρ))).1
    have hq' := (abs_le.mp (leftEig_step hqr (herr x hxρ))).2
    rw [hnp] at hp'
    rw [hnq] at hq'
    have h2 := hinv (x - x₀)
    have h3 := shrink hC0 hK0 (show 0 ≤ p - m by linarith) h2
    have h4 := mul_le_mul_of_nonneg_right hqm (show 0 ≤ G (x - x₀) from norm_nonneg _)
    exact saddle_step (e := (p - m) / (2 * (C * K)) * ‖x - x₀‖) (by linarith) (by linarith) h3 h4
  · show ‖leftEig p b d (t • z)‖ - ‖leftEig q b d (t • z)‖ = t * (‖leftEig p b d z‖ - ‖leftEig q b d z‖)
    rw [leftEig_smul, leftEig_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]; ring
  · have hbc : (b:ℂ) ≠ 0 := by exact_mod_cast hb
    have e1 : leftEig q b d ((1:ℝ), (d - q) / b) = 0 := by unfold leftEig; push_cast; field_simp; ring
    have e2 : leftEig p b d ((1:ℝ), (d - q) / b) = ((w:ℝ):ℂ) := by
      unfold leftEig; push_cast; field_simp; rw [hp, hq]; push_cast; ring
    show 0 < ‖leftEig p b d _‖ - ‖leftEig q b d _‖
    rw [e1, e2, norm_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw0]
    exact hw0

/-- The feedback map of Section 4.6 with a general response `φ`. -/
noncomputable def feedbackMap (κ l c : ℝ) (φ : ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - κ) * z.1 + c * (2 * z.2 - 1), (1 - l) * z.2 + l * φ z.1)

theorem feedbackMap_fixed (κ l c : ℝ) {φ : ℝ → ℝ} (h0 : φ 0 = 1 / 2) : feedbackMap κ l c φ (0, 1 / 2) = (0, 1 / 2) := by
  simp only [feedbackMap, h0]; ext <;> ring

theorem feedbackMap_deriv (κ l c : ℝ) {φ : ℝ → ℝ} {s : ℝ} (hφ : HasDerivAt φ (-s) 0) :
    HasFDerivAt (feedbackMap κ l c φ) (planar (1 - κ) (2 * c) (-(l * s)) (1 - l)) (0, 1 / 2) := by
  have h1 : HasFDerivAt (fun z : ℝ × ℝ => z.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) ((0:ℝ), (1 / 2:ℝ)) := hasFDerivAt_fst
  have h2 : HasFDerivAt (fun z : ℝ × ℝ => z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0:ℝ), (1 / 2:ℝ)) := hasFDerivAt_snd
  have h3 : HasFDerivAt (fun z : ℝ × ℝ => φ z.1) ((-s) • ContinuousLinearMap.fst ℝ ℝ ℝ) ((0:ℝ), (1 / 2:ℝ)) :=
    HasDerivAt.comp_hasFDerivAt ((0:ℝ), (1 / 2:ℝ)) (f := fun z : ℝ × ℝ => z.1) hφ h1
  have a := (h1.const_mul (1 - κ)).add (((h2.const_mul 2).sub_const 1).const_mul c)
  have b := (h2.const_mul (1 - l)).add (h3.const_mul l)
  refine (a.prodMk b).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro z
  rw [planar_apply]
  ext <;> simp <;> ring

/-- The general response: stable inside the printed interval. -/
theorem general_stable {κ l c s : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1) (hc : 0 < c) {φ : ℝ → ℝ}
    (h0 : φ 0 = 1 / 2) (hφ : HasDerivAt φ (-s) 0) (hs1 : -κ / (2 * c) < s) (hs2 : s < (κ + l - κ * l) / (2 * c * l)) :
    LocallyStable (feedbackMap κ l c φ) (0, 1 / 2) := by
  obtain ⟨h1, h2⟩ := (stability_interval hl hc).mpr ⟨hs1, hs2⟩
  have h3 := third_condition hκ1 hl hl1 ((mul_pos_iff_of_pos_left hl).mp h1)
  exact stable_of_schur (feedbackMap_deriv κ l c hφ) (feedbackMap_fixed κ l c h0) (planar_cayley _ _ _ _)
    (by nlinarith) (by nlinarith) (by nlinarith)

/-- Unstable above the interval. -/
theorem general_unstable_above {κ l c s : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1) (hc : 0 < c)
    {φ : ℝ → ℝ} (h0 : φ 0 = 1 / 2) (hφ : HasDerivAt φ (-s) 0) (hs : (κ + l - κ * l) / (2 * c * l) < s) :
    LocallyUnstable (feedbackMap κ l c φ) (0, 1 / 2) := by
  rw [div_lt_iff₀ (by positivity)] at hs
  exact unstable_of_det (feedbackMap_deriv κ l c hφ) (feedbackMap_fixed κ l c h0) (by positivity) (by nlinarith)
    (by nlinarith)

/-- Unstable below the interval, unless both adjustment speeds equal one. -/
theorem general_unstable_below {κ l c s : ℝ} (hl : 0 < l) (hc : 0 < c) (hκl : κ + l < 2)
    {φ : ℝ → ℝ} (h0 : φ 0 = 1 / 2) (hφ : HasDerivAt φ (-s) 0) (hs : s < -κ / (2 * c)) :
    LocallyUnstable (feedbackMap κ l c φ) (0, 1 / 2) := by
  rw [lt_div_iff₀ (by positivity)] at hs
  exact unstable_of_saddle (feedbackMap_deriv κ l c hφ) (feedbackMap_fixed κ l c h0) (by positivity) (by linarith)
    (by nlinarith)

theorem response_deriv (β : ℝ) : HasDerivAt (fun h : ℝ => 1 / 2 - β * Real.tanh (h / 2)) (-(β / 2)) 0 := by
  have h1 : HasDerivAt (fun h : ℝ => h / 2) (1 / 2) 0 := (hasDerivAt_id (0:ℝ)).div_const 2
  have h2 := (h1.sinh).div (h1.cosh) (Real.cosh_pos _).ne'
  have h3 := (h2.const_mul β).const_sub (1 / 2)
  have e : (fun h : ℝ => 1 / 2 - β * Real.tanh (h / 2)) = fun h : ℝ => 1 / 2 - β * (Real.sinh (h / 2) / Real.cosh (h / 2)) := by
    funext h; rw [Real.tanh_eq_sinh_div_cosh]
  rw [e]
  convert h3 using 1
  simp; ring

/-- Theorem 14. -/
theorem feedback_stability {κ l c β : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hl : 0 < l) (hl1 : l ≤ 1) (hc : 0 < c) (hβ : 0 < β) :
    let f := feedbackMap κ l c fun h => 1 / 2 - β * Real.tanh (h / 2)
    ((1 - κ) * (1 - l) + c * l * β < 1 → LocallyStable f (0, 1 / 2)) ∧
    (1 < (1 - κ) * (1 - l) + c * l * β → LocallyUnstable f (0, 1 / 2)) := by
  intro f
  have h0 : (fun h : ℝ => 1 / 2 - β * Real.tanh (h / 2)) 0 = 1 / 2 := by simp
  constructor
  · intro h
    refine general_stable hκ hκ1 hl hl1 hc h0 (response_deriv β) ?_ ?_
    · rw [div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hc hβ]
    · rw [lt_div_iff₀ (by positivity)]; nlinarith
  · intro h
    refine general_unstable_above hκ hκ1 hl hl1 hc h0 (response_deriv β) ?_
    rw [div_lt_iff₀ (by positivity)]; nlinarith

end Landscapes
