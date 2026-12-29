import Landscapes.Hellinger

/-! Section 3: filtrations of the model complex, barriers and the meaning of a long bar. -/

open Finset

namespace Landscapes

variable {ι κ : Type*} [Fintype κ]

/-- The simplices present at similarity `δ` and adequacy `a`. -/
def complexAt (d : ι → ι → ℝ) (f : ι → ℝ) (δ a : ℝ) : Set (Finset ι) :=
  {σ | σ.Nonempty ∧ (∀ i ∈ σ, ∀ j ∈ σ, d i j ≤ δ) ∧ ∀ i ∈ σ, f i ≤ a}

/-- Proposition 4: changes of at most `2η` in the distances and `c` in the adequacy values shift the complex. -/
theorem complex_shift {d d' : ι → ι → ℝ} {f f' : ι → ℝ} {η c : ℝ} (hd : ∀ i j, |d i j - d' i j| ≤ 2 * η)
    (hf : ∀ i, |f i - f' i| ≤ c) (δ a : ℝ) : complexAt d f δ a ⊆ complexAt d' f' (δ + 2 * η) (a + c) := by
  rintro σ ⟨h0, h1, h2⟩
  refine ⟨h0, fun i hi j hj => ?_, fun i hi => ?_⟩
  · have := (abs_le.mp (hd i j)).1; linarith [h1 i hi j hj]
  · have := (abs_le.mp (hf i)).1; linarith [h2 i hi]

/-- The interleaving behind Theorem 2: moving the data law by `ε` in Hellinger distance shifts the adequacy
filtration by at most `ε`, in both directions. -/
theorem adequacy_interleaving {M : ι → κ → ℝ} (hM : ∀ i, IsLaw (M i)) {P Q : κ → ℝ} (hP : IsLaw P) (hQ : IsLaw Q)
    (δ a : ℝ) :
    let d := fun i j => hell (M i) (M j)
    complexAt d (fun i => hell P (M i)) δ a ⊆ complexAt d (fun i => hell Q (M i)) δ (a + hell P Q) ∧
    complexAt d (fun i => hell Q (M i)) δ a ⊆ complexAt d (fun i => hell P (M i)) δ (a + hell P Q) := by
  intro d
  constructor
  · have := complex_shift (d := d) (d' := d) (η := 0) (fun i j => by simp) (fun i => abs_hell_sub_le hP hQ (hM i)) δ a
    simpa using this
  · have h' : ∀ i, |hell Q (M i) - hell P (M i)| ≤ hell P Q := fun i => by
      rw [hell_symm P Q]; exact abs_hell_sub_le hQ hP (hM i)
    have := complex_shift (d := d) (d' := d) (η := 0) (fun i j => by simp)
      h' δ a
    simpa using this

/-- If no distance is within `2η` of `δ`, matched dictionaries have the same edges. -/
theorem same_edges {d d' : ι → ι → ℝ} {η δ : ℝ} (hd : ∀ i j, |d i j - d' i j| ≤ 2 * η)
    (hm : ∀ i j, 2 * η < |d i j - δ|) (i j : ι) : d i j ≤ δ ↔ d' i j ≤ δ := by
  have h1 := abs_le.mp (hd i j)
  have h2 := hm i j
  rcases le_total (d i j) δ with h | h
  · rw [abs_of_nonpos (by linarith)] at h2; constructor <;> intro <;> linarith
  · rw [abs_of_nonneg (by linarith)] at h2; constructor <;> intro <;> linarith

/-- `j` can be reached from `i` through models of adequacy value at most `a`. -/
def Reach (adj : ι → ι → Prop) (f : ι → ℝ) (a : ℝ) (i : ι) : ι → Prop :=
  Relation.ReflTransGen (fun x y => adj x y ∧ f y ≤ a) i

/-- `D` is the death level of the component born at `i`: the least level at which it reaches a more adequate model
(Proposition 5, by the elder rule). -/
structure IsDeath (adj : ι → ι → Prop) (f : ι → ℝ) (i : ι) (D : ℝ) : Prop where
  reached : ∃ j, f j < f i ∧ Reach adj f D i j
  least : ∀ a j, f i ≤ a → f j < f i → Reach adj f a i j → D ≤ a

/-- Proposition 6, first part: every chain of steps from `i` to a more adequate model passes a model at least as
inadequate as the death level. -/
theorem long_bar {adj : ι → ι → Prop} {f : ι → ℝ} {i j : ι} {D : ℝ} (h : IsDeath adj f i D) (hD : f i < D)
    (hj : f j < f i) : ¬ Relation.ReflTransGen (fun x y => adj x y ∧ f y < D) i j := by
  intro hw
  have key : ∃ a, a < D ∧ f i ≤ a ∧ Reach adj f a i j := by
    clear hj
    induction hw with
    | refl => exact ⟨f i, hD, le_rfl, Relation.ReflTransGen.refl⟩
    | tail _ hs ih =>
      obtain ⟨a, ha, hia, hr⟩ := ih
      refine ⟨max a (f _), max_lt ha hs.2, le_max_of_le_left hia, Relation.ReflTransGen.tail ?_ ⟨hs.1, le_max_right _ _⟩⟩
      exact Relation.ReflTransGen.mono (fun _ _ hxy => ⟨hxy.1, hxy.2.trans (le_max_left _ _)⟩) hr
  obtain ⟨a, ha, hia, hr⟩ := key
  exact absurd (h.least a j hia hj hr) (not_le.mpr ha)

/-- The floor on the log-score loss of that model: `KL ≥ -2 log (1 - D²)`. -/
theorem kl_floor {P M : κ → ℝ} (hP : IsLaw P) (hPp : ∀ x, 0 < P x) (hM : IsLaw M) (hMp : ∀ x, 0 < M x) {D : ℝ}
    (hD0 : 0 ≤ D) (hD1 : D < 1) (h : D ≤ hell P M) : -2 * Real.log (1 - D ^ 2) ≤ kl P M := by
  have h1 := exp_neg_kl_le_affinity (q := M) hP hPp hMp
  have h2 : D ^ 2 ≤ hellSq P M := by rw [← hell_sq hP hM]; exact pow_le_pow_left₀ hD0 h 2
  unfold hellSq at h2
  have h3 : 0 < 1 - D ^ 2 := by nlinarith
  have h4 : -(kl P M) / 2 ≤ Real.log (1 - D ^ 2) := by
    rw [Real.le_log_iff_exp_le h3]; linarith
  linarith

/-- Barrier stability: if adequacy values move by at most `c`, so does the least level reaching a given model. -/
theorem reach_shift {adj : ι → ι → Prop} {f g : ι → ℝ} {c a : ℝ} (h : ∀ i, |f i - g i| ≤ c) {i j : ι}
    (hr : Reach adj f a i j) : Reach adj g (a + c) i j :=
  Relation.ReflTransGen.mono (fun x y hxy => ⟨hxy.1, by have := (abs_le.mp (h y)).1; linarith [hxy.2]⟩) hr

/-- Proposition 7 for differentiable birth and death: the bar shrinks when death does not rise faster than birth. -/
theorem lifetime_antitone {b D : ℝ → ℝ} {s t : ℝ} (hb : Differentiable ℝ b) (hD : Differentiable ℝ D)
    (h : ∀ x ∈ Set.Ioo s t, deriv D x ≤ deriv b x) : AntitoneOn (fun x => D x - b x) (Set.Icc s t) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc s t) (hD.sub hb).continuous.continuousOn
    (hD.sub hb).differentiableOn fun x hx => ?_
  rw [interior_Icc] at hx
  have : deriv (fun x => D x - b x) x = deriv D x - deriv b x := deriv_fun_sub (hD x) (hb x)
  rw [this]; linarith [h x hx]

end Landscapes
