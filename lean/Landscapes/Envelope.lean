import Landscapes.Risk
import Landscapes.Layers

/-! Theorem 16 (attainment), Proposition 17 in full, and the allocation problem of the supplement. -/

open Finset

namespace Landscapes

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The sharp envelope. -/
noncomputable def envelope (s ε : ℝ) : ℝ :=
  Real.sin (min (Real.pi / 2) (Real.arcsin √s + Real.arccos (1 - ε ^ 2))) ^ 2

/-- The law that rescales `S` on the event and off it, so that the event has probability `q`. -/
noncomputable def reweight [DecidableEq κ] (S : κ → ℝ) (A : Finset κ) (s q : ℝ) : κ → ℝ :=
  fun x => if x ∈ A then q / s * S x else (1 - q) / (1 - s) * S x

/-- Theorem 16, attainment: some law in the ball gives the event exactly the envelope probability. -/
theorem envelope_attained [DecidableEq κ] {S : κ → ℝ} (hS : IsLaw S) (A : Finset κ) {s ε : ℝ} (hA : ∑ x ∈ A, S x = s)
    (hs0 : 0 < s) (hs1 : s < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∃ P : κ → ℝ, IsLaw P ∧ hell P S ≤ ε ∧ ∑ x ∈ A, P x = envelope s ε := by
  set θ := Real.arcsin √s with hθ
  set φ := Real.arccos (1 - ε ^ 2) with hφ
  set t := min (Real.pi / 2) (θ + φ) with ht
  have hθ0 : 0 ≤ θ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
  have hθ1 : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hφ0 : 0 ≤ φ := Real.arccos_nonneg _
  have ht0 : θ ≤ t := le_min hθ1 (by linarith)
  have ht1 : t ≤ Real.pi / 2 := min_le_left _ _
  have ht2 : t - θ ≤ φ := by have := min_le_right (Real.pi / 2) (θ + φ); linarith
  have hsin : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht1⟩
  have hsθ : Real.sin θ = √s := Real.sin_arcsin (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr hs1.le)
  have hcθ : Real.cos θ = √(1 - s) := by rw [hθ, Real.cos_arcsin, Real.sq_sqrt hs0.le]
  set q := Real.sin t ^ 2 with hq
  have hq' : 1 - q = Real.cos t ^ 2 := by rw [hq]; linarith [Real.sin_sq_add_cos_sq t]
  have h1s : 0 < 1 - s := by linarith
  have hc : ∑ x ∈ Aᶜ, S x = 1 - s := by
    have := Finset.sum_add_sum_compl A S
    rw [hS.sum_one, hA] at this; linarith
  have hr1 : 0 ≤ q / s := div_nonneg (sq_nonneg _) hs0.le
  have hr2 : 0 ≤ (1 - q) / (1 - s) := div_nonneg (by rw [hq']; exact sq_nonneg _) h1s.le
  have eA : ∑ x ∈ A, reweight S A s q x = q := by
    rw [Finset.sum_congr rfl fun x hx => show reweight S A s q x = q / s * S x from if_pos hx, ← Finset.mul_sum, hA]
    exact div_mul_cancel₀ _ hs0.ne'
  have eC : ∑ x ∈ Aᶜ, reweight S A s q x = 1 - q := by
    rw [Finset.sum_congr rfl fun x hx => show reweight S A s q x = (1 - q) / (1 - s) * S x from
      if_neg (Finset.mem_compl.mp hx), ← Finset.mul_sum, hc]
    exact div_mul_cancel₀ _ h1s.ne'
  have hP : IsLaw (reweight S A s q) := by
    refine ⟨fun x => ?_, ?_⟩
    · unfold reweight
      split_ifs
      · exact mul_nonneg hr1 (hS.nonneg x)
      · exact mul_nonneg hr2 (hS.nonneg x)
    · rw [← Finset.sum_add_sum_compl A, eA, eC]; ring
  refine ⟨reweight S A s q, hP, ?_, eA⟩
  have hroot : ∀ r x : ℝ, 0 ≤ r → 0 ≤ x → √(r * x * x) = √r * x := fun r x hr hx => by
    rw [mul_assoc, Real.sqrt_mul hr, Real.sqrt_mul_self hx]
  have aA : ∑ x ∈ A, √(reweight S A s q x * S x) = Real.sin t * Real.sin θ := by
    rw [Finset.sum_congr rfl fun x hx => show √(reweight S A s q x * S x) = √(q / s) * S x by
      rw [show reweight S A s q x = q / s * S x from if_pos hx]; exact hroot _ _ hr1 (hS.nonneg x),
      ← Finset.mul_sum, hA, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsin, hsθ]
    have : √s ≠ 0 := (Real.sqrt_pos.mpr hs0).ne'
    field_simp
    rw [Real.sq_sqrt hs0.le]
  have aC : ∑ x ∈ Aᶜ, √(reweight S A s q x * S x) = Real.cos t * Real.cos θ := by
    rw [Finset.sum_congr rfl fun x hx => show √(reweight S A s q x * S x) = √((1 - q) / (1 - s)) * S x by
      rw [show reweight S A s q x = (1 - q) / (1 - s) * S x from if_neg (Finset.mem_compl.mp hx)]
      exact hroot _ _ hr2 (hS.nonneg x),
      ← Finset.mul_sum, hc, hq', Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hcos, hcθ]
    have : √(1 - s) ≠ 0 := (Real.sqrt_pos.mpr h1s).ne'
    field_simp
    rw [Real.sq_sqrt h1s.le]
  have haff : affinity (reweight S A s q) S = Real.cos (t - θ) := by
    unfold affinity
    rw [← Finset.sum_add_sum_compl A, aA, aC, Real.cos_sub]; ring
  have hge : 1 - ε ^ 2 ≤ Real.cos (t - θ) := by
    have h1 : Real.cos φ = 1 - ε ^ 2 := Real.cos_arccos (by nlinarith) (by nlinarith [sq_nonneg ε])
    rw [← h1]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (Real.arccos_le_pi _) ht2
  unfold hell hellSq
  rw [haff]
  exact Real.sqrt_le_iff.mpr ⟨hε0, by linarith⟩

/-- When all distances between different models are equal, the connection scale is the distance itself. -/
theorem equal_scale [DecidableEq ι] {e : ℝ} (he : 0 ≤ e) :
    IsScale (fun i j : ι => if i = j then 0 else e) (fun i j => if i = j then 0 else e) := by
  refine ⟨fun i j => by split_ifs <;> [exact le_rfl; exact he], fun i j r hr => ⟨fun h => ?_, fun h =>
    Relation.ReflTransGen.single h⟩⟩
  by_cases hij : i = j
  · simpa [hij] using hr
  · by_contra hcon
    have hcon' : r < e := by simpa [hij] using hcon
    have : ∀ k, Joined (fun i j : ι => if i = j then 0 else e) r i k → i = k := by
      intro k hk
      induction hk with
      | refl => rfl
      | @tail b c _ hstep ih =>
        by_contra hne
        have hbc : b ≠ c := fun hbc => hne (ih.trans hbc)
        have : e ≤ r := by simpa [hbc] using hstep
        linarith
    exact hij (this j h)

/-- The dictionary of Proposition 17: outcome `none` is the event, and model `i` leans towards outcome `some i`. -/
noncomputable def tilted [DecidableEq ι] (s a θ : ℝ) (i : ι) : Option ι → ℝ
  | none => s
  | some j => (1 - s) * (a + if j = i then θ else 0)

theorem tilted_isLaw [DecidableEq ι] [Nonempty ι] {s θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (i : ι) :
    IsLaw (tilted s ((1 - θ) / Fintype.card ι) θ i) := by
  have hK : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine ⟨fun x => ?_, ?_⟩
  · cases x with
    | none => exact hs0
    | some j =>
      refine mul_nonneg (by linarith) (add_nonneg (div_nonneg (by linarith) hK.le) ?_)
      split_ifs <;> [exact h0; exact le_rfl]
  · rw [Fintype.sum_option]
    simp only [tilted]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
      nsmul_eq_mul, Finset.card_univ]
    field_simp
    ring

theorem tilted_hellSq [DecidableEq ι] [Nonempty ι] {s θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    {i k : ι} (hik : i ≠ k) :
    let a := (1 - θ) / Fintype.card ι
    hellSq (tilted s a θ i) (tilted s a θ k) = (1 - s) * (θ + 2 * a - 2 * √(a * (a + θ))) := by
  intro a
  have hK : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have ha : 0 ≤ a := div_nonneg (by linarith) hK.le
  have hKa : (Fintype.card ι : ℝ) * a = 1 - θ := by simp only [a]; field_simp
  set r := √(a * (a + θ)) with hr
  have hterm : ∀ j, √(tilted s a θ i (some j) * tilted s a θ k (some j))
      = (1 - s) * (a + (if j = i then r - a else 0) + (if j = k then r - a else 0)) := by
    intro j
    have hfac : ∀ x y : ℝ, √((1 - s) * x * ((1 - s) * y)) = (1 - s) * √(x * y) := fun x y => by
      rw [show (1 - s) * x * ((1 - s) * y) = (1 - s) * (1 - s) * (x * y) by ring,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (by linarith)]
    simp only [tilted, hfac]
    by_cases hi : j = i
    · have hk : j ≠ k := fun h => hik (hi.symm.trans h)
      rw [if_pos hi, if_neg hk, if_pos hi, if_neg hk, add_zero, add_zero, mul_comm (a + θ) a]; ring
    · by_cases hk : j = k
      · rw [if_neg hi, if_pos hk, if_neg hi, if_pos hk, add_zero]; ring
      · rw [if_neg hi, if_neg hk, if_neg hi, if_neg hk, add_zero, Real.sqrt_mul_self ha]; ring
  unfold hellSq affinity
  rw [Fintype.sum_option]
  simp only [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq',
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), nsmul_eq_mul, Finset.card_univ, hKa]
  show 1 - (√(s * s) + _) = _
  rw [Real.sqrt_mul_self hs0]
  ring

/-- Proposition 17. For every event probability `s`, radius `ε` and diversity `d < √(1 - s)` there is a dictionary with
equal weights, diversity `d` and event probability `s` in every model, for which the sharp envelope is still attained. -/
theorem diversity_does_not_tighten {s ε d : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hd0 : 0 ≤ d)
    (hd : d < √(1 - s)) :
    ∃ (K : ℕ) (M : Fin K → Option (Fin K) → ℝ) (u : Fin K → Fin K → ℝ) (p : Fin K → ℝ), IsLaw p ∧ (∀ i, IsLaw (M i)) ∧
      (∀ i, M i none = s) ∧ IsScale (fun i j => hell (M i) (M j)) u ∧ diversity u p = d ∧
      (∀ P, IsLaw P → (∃ i, hell P (M i) ≤ ε) → P none ≤ envelope s ε) ∧
      ∃ P, IsLaw P ∧ (∃ i, hell P (M i) ≤ ε) ∧ P none = envelope s ε := by
  classical
  have hrt : 0 < √(1 - s) := lt_of_le_of_lt hd0 hd
  -- enough models
  obtain ⟨n, hn⟩ := exists_nat_gt (√(1 - s) / (√(1 - s) - d))
  rw [div_lt_iff₀ (by linarith)] at hn
  set K := n + 1 with hK
  have hKr : (0:ℝ) < K := by rw [hK]; positivity
  have hKd : d ≤ (1 - 1 / (K:ℝ)) * √(1 - s) := by
    have h1 : √(1 - s) ≤ K * (√(1 - s) - d) := by rw [hK]; push_cast; nlinarith
    have h2 : √(1 - s) / K ≤ √(1 - s) - d := by rw [div_le_iff₀ hKr]; linarith
    calc d ≤ √(1 - s) - √(1 - s) / K := by linarith
      _ = _ := by ring
  haveI : Nonempty (Fin K) := ⟨⟨0, Nat.succ_pos n⟩⟩
  -- the common distance as a function of the lean
  let e : ℝ → ℝ := fun θ => √((1 - s) * (θ + 2 * ((1 - θ) / K) - 2 * √((1 - θ) / K * ((1 - θ) / K + θ))))
  have he : Continuous e := by fun_prop
  have he0 : e 0 = 0 := by
    simp only [e, sub_zero, add_zero, zero_add]
    rw [Real.sqrt_mul_self (by positivity)]; simp
  have he1 : e 1 = √(1 - s) := by simp [e]
  obtain ⟨θ, hθ, hθd⟩ := intermediate_value_Icc (zero_le_one' ℝ) ((continuous_const.mul he).continuousOn (s := Set.Icc 0 1))
    (show d ∈ Set.Icc ((1 - 1 / (K:ℝ)) * e 0) ((1 - 1 / (K:ℝ)) * e 1) by rw [he0, he1, mul_zero]; exact ⟨hd0, hKd⟩)
  have hlaw : ∀ i : Fin K, IsLaw (tilted s ((1 - θ) / K) θ i) := fun i => by
    have := tilted_isLaw (ι := Fin K) hs0.le hs1.le hθ.1 hθ.2 i
    rwa [Fintype.card_fin] at this
  have hdist : (fun i j : Fin K => hell (tilted s ((1 - θ) / K) θ i) (tilted s ((1 - θ) / K) θ j))
      = fun i j => if i = j then 0 else e θ := by
    funext i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, hell_eq_dist (hlaw i) (hlaw i), dist_self]
    · rw [if_neg hij]
      have := tilted_hellSq (ι := Fin K) hs0.le hs1.le hθ.1 hθ.2 hij
      simp only [Fintype.card_fin] at this
      unfold hell; rw [this]
  refine ⟨K, fun i => tilted s ((1 - θ) / K) θ i, fun i j => if i = j then 0 else e θ, fun _ => 1 / K,
    ⟨fun _ => by positivity, ?_⟩, hlaw, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  · rw [hdist]; exact equal_scale (Real.sqrt_nonneg _)
  · rw [← hθd]
    unfold diversity
    have hterm : ∀ i j : Fin K, 1 / (K:ℝ) * (1 / K) * (if i = j then 0 else e θ)
        = 1 / (K:ℝ) * (1 / K) * e θ - if i = j then 1 / (K:ℝ) * (1 / K) * e θ else 0 := fun i j => by
      split_ifs <;> ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · rintro P hP ⟨i, hi⟩
    have := event_envelope hP (hlaw i) {none} hi
    simpa [envelope, tilted] using this
  · obtain ⟨P, hP, hPi, hPe⟩ := envelope_attained (hlaw ⟨0, Nat.succ_pos n⟩) {none} (s := s) (by simp [tilted]) hs0 hs1 hε0 hε1
    exact ⟨P, hP, ⟨_, hPi⟩, by simpa using hPe⟩

/-- Supplement, allocation problem: the most diverse weights under a score constraint exist and are unique. -/
theorem allocation_exists_unique [DecidableEq ι] {d u : ι → ι → ℝ} (hu : IsScale d u) (hs : ∀ i j, d i j = d j i)
    (h1 : ∀ i j, u i j ≤ 1) {m : ℝ} (hm : 0 < m) (hsep : ∀ i j, i ≠ j → m ≤ u i j) (D : ι → ℝ) (i₀ : ι)
    {b : ℝ} (hb : D i₀ ≤ b) :
    ∃! p : ι → ℝ, (IsLaw p ∧ mean p D ≤ b) ∧ ∀ q, IsLaw q → mean q D ≤ b → diversity u q ≤ diversity u p := by
  have hcont : Continuous (diversity u) := by unfold diversity; fun_prop
  have hcD : Continuous fun p : ι → ℝ => mean p D := by unfold mean; fun_prop
  have hcomp : IsCompact (stdSimplex ℝ ι ∩ {p | mean p D ≤ b}) :=
    (isCompact_stdSimplex ι).inter_right (isClosed_le hcD continuous_const)
  have hmem : ∀ p, p ∈ stdSimplex ℝ ι ∩ {p | mean p D ≤ b} ↔ IsLaw p ∧ mean p D ≤ b := fun p =>
    ⟨fun h => ⟨⟨h.1.1, h.1.2⟩, h.2⟩, fun h => ⟨⟨h.1.nonneg, h.1.sum_one⟩, h.2⟩⟩
  have hne : (stdSimplex ℝ ι ∩ {p | mean p D ≤ b}).Nonempty := by
    refine ⟨fun i => if i = i₀ then 1 else 0, (hmem _).mpr ⟨⟨fun i => by dsimp only; split_ifs <;> norm_num, by simp⟩, ?_⟩⟩
    unfold mean; simpa using hb
  obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  have hp' := (hmem p).mp hp
  refine ⟨p, ⟨hp', fun q hq hqb => hmax ((hmem q).mpr ⟨hq, hqb⟩)⟩, ?_⟩
  rintro q ⟨⟨hq, hqb⟩, hqmax⟩
  by_contra hne'
  have hstrict := diversity_strictly_concave hu hs h1 hm hsep (hp'.1.sum_one.trans hq.sum_one.symm) (Ne.symm hne')
    (t := 1 / 2) (by norm_num) (by norm_num)
  have hmid : IsLaw (fun i => 1 / 2 * p i + (1 - 1 / 2) * q i) :=
    ⟨fun i => add_nonneg (mul_nonneg (by norm_num) (hp'.1.nonneg i)) (mul_nonneg (by norm_num) (hq.nonneg i)), by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp'.1.sum_one, hq.sum_one]; norm_num⟩
  have hmidb : mean (fun i => 1 / 2 * p i + (1 - 1 / 2) * q i) D ≤ b := by
    have e : mean (fun i => 1 / 2 * p i + (1 - 1 / 2) * q i) D = 1 / 2 * mean p D + 1 / 2 * mean q D := by
      unfold mean; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]; linarith [hp'.2]
  have a := hmax ((hmem _).mpr ⟨hmid, hmidb⟩)
  have c := hqmax p hp'.1 hp'.2
  have a' : diversity u (fun i => 1 / 2 * p i + (1 - 1 / 2) * q i) ≤ diversity u p := a
  linarith

/-- The two-model case: the second weight is `min (1/2) (τ / g)`. -/
theorem two_model_allocation {g τ w : ℝ} (hg : 0 < g) (hw0 : 0 ≤ w) (hw : w * g ≤ τ) :
    w * (1 - w) ≤ min (1 / 2) (τ / g) * (1 - min (1 / 2) (τ / g)) := by
  have h : w ≤ τ / g := by rwa [le_div_iff₀ hg]
  rcases le_total (1 / 2) (τ / g) with hc | hc
  · rw [min_eq_left hc]; nlinarith [sq_nonneg (w - 1 / 2)]
  · rw [min_eq_right hc]; nlinarith

end Landscapes
