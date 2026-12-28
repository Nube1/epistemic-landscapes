import Landscapes.Hellinger

/-! Theorems 8, 9 and 12: the scale at which models connect, and the diversity built from it. -/

open Finset

namespace Landscapes

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `i` and `j` are joined at scale `r` by a chain of steps of length at most `r`. -/
def Joined (d : ι → ι → ℝ) (r : ℝ) : ι → ι → Prop := Relation.ReflTransGen fun a b => d a b ≤ r

/-- `u` is the connection scale of `d`: the least scale at which two models are joined. This is the minimax path
length of the paper. -/
structure IsScale (d u : ι → ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ u i j
  iff : ∀ i j r, 0 ≤ r → (Joined d r i j ↔ u i j ≤ r)

omit [Fintype ι] in
theorem Joined.mono {d : ι → ι → ℝ} {r s : ℝ} (h : r ≤ s) {i j : ι} (hj : Joined d r i j) : Joined d s i j :=
  Relation.ReflTransGen.mono (fun _ _ hab => hab.trans h) hj

/-- The connection scale exists for every finite dictionary. -/
theorem exists_scale {d : ι → ι → ℝ} (h0 : ∀ i, d i i = 0) (hd : ∀ i j, 0 ≤ d i j) : ∃ u, IsScale d u := by
  classical
  let V : Finset ℝ := Finset.univ.image fun x : ι × ι => d x.1 x.2
  have hV : ∀ a b, d a b ∈ V := fun a b => Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
  let S : ι → ι → Finset ℝ := fun i j => V.filter fun r => 0 ≤ r ∧ Joined d r i j
  have hS : ∀ i j, (S i j).Nonempty := fun i j =>
    ⟨d i j, Finset.mem_filter.mpr ⟨hV i j, hd i j, Relation.ReflTransGen.single le_rfl⟩⟩
  refine ⟨fun i j => (S i j).min' (hS i j), ⟨fun i j => ?_, fun i j r hr => ⟨fun hj => ?_, fun hu => ?_⟩⟩⟩
  · exact (Finset.mem_filter.mp ((S i j).min'_mem (hS i j))).2.1
  · let T : Finset ℝ := V.filter fun t => 0 ≤ t ∧ t ≤ r
    have hT : T.Nonempty := ⟨d i i, Finset.mem_filter.mpr ⟨hV i i, by rw [h0], by rw [h0]; exact hr⟩⟩
    have hm := Finset.mem_filter.mp (T.max'_mem hT)
    have hj' : Joined d (T.max' hT) i j := Relation.ReflTransGen.mono
      (fun a b hab => T.le_max' _ (Finset.mem_filter.mpr ⟨hV a b, hd a b, hab⟩)) hj
    exact ((S i j).min'_le _ (Finset.mem_filter.mpr ⟨hm.1, hm.2.1, hj'⟩)).trans hm.2.2
  · exact (Finset.mem_filter.mp ((S i j).min'_mem (hS i j))).2.2.mono hu

namespace IsScale

variable {d u : ι → ι → ℝ}

theorem joined (h : IsScale d u) (i j : ι) : Joined d (u i j) i j := (h.iff i j _ (h.nonneg i j)).mpr le_rfl

theorem diag (h : IsScale d u) (i : ι) : u i i = 0 :=
  le_antisymm ((h.iff i i 0 le_rfl).mp Relation.ReflTransGen.refl) (h.nonneg i i)

theorem le_dist (h : IsScale d u) (hd : ∀ i j, 0 ≤ d i j) (i j : ι) : u i j ≤ d i j :=
  (h.iff i j _ (hd i j)).mp (Relation.ReflTransGen.single le_rfl)

/-- Theorem 8: the strong triangle inequality. -/
theorem ultra (h : IsScale d u) (i j l : ι) : u i j ≤ max (u i l) (u l j) :=
  (h.iff i j _ (le_max_of_le_left (h.nonneg i l))).mp
    (((h.joined i l).mono (le_max_left _ _)).trans ((h.joined l j).mono (le_max_right _ _)))

theorem symm (h : IsScale d u) (hd : ∀ i j, d i j = d j i) (i j : ι) : u i j = u j i := by
  have key : ∀ a b, u b a ≤ u a b := fun a b =>
    (h.iff b a _ (h.nonneg a b)).mp
      (Relation.ReflTransGen.symmetric (fun x y hxy => by rw [hd y x]; exact hxy) (h.joined a b))
  exact le_antisymm (key j i) (key i j)

/-- The scale is unique. -/
theorem unique {u' : ι → ι → ℝ} (h : IsScale d u) (h' : IsScale d u') : u = u' := by
  funext i j
  exact le_antisymm ((h.iff i j _ (h'.nonneg i j)).mp (h'.joined i j)) ((h'.iff i j _ (h.nonneg i j)).mp (h.joined i j))

/-- Moving every distance by at most `c` moves every connection scale by at most `c`. -/
theorem perturb {d' u' : ι → ι → ℝ} (h : IsScale d u) (h' : IsScale d' u') {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i j, |d i j - d' i j| ≤ c) (i j : ι) : |u i j - u' i j| ≤ c := by
  have key : ∀ {e e' v v' : ι → ι → ℝ}, IsScale e v → IsScale e' v' → (∀ i j, |e i j - e' i j| ≤ c) →
      v' i j ≤ v i j + c := fun {e e' v v'} hv hv' he =>
    (hv'.iff i j _ (add_nonneg (hv.nonneg i j) hc)).mp
      (Relation.ReflTransGen.mono (fun a b hab => by have := (abs_le.mp (he a b)).1; linarith) (hv.joined i j))
  rw [abs_sub_le_iff]
  constructor
  · linarith [key h' h fun i j => by rw [abs_sub_comm]; exact hd i j]
  · linarith [key h h' hd]

end IsScale

/-- Group a weighted sum by the value of `e`. -/
theorem sum_push [DecidableEq ι] (e : κ → ι) (w : κ → ℝ) (f : ι → ℝ) :
    ∑ a, w a * f (e a) = ∑ i, (∑ a with e a = i, w a) * f i := by
  rw [← Finset.sum_fiberwise Finset.univ e fun a => w a * f (e a)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]

/-- Theorem 8, duplicate invariance: if several labels carry the same model, only their total weight matters. -/
theorem duplicate_invariance [DecidableEq ι] {d u : ι → ι → ℝ} (h : IsScale d u) (h0 : ∀ i, d i i = 0)
    {e : κ → ι} (he : Function.Surjective e) (w : κ → ℝ) :
    IsScale (fun a b => d (e a) (e b)) (fun a b => u (e a) (e b)) ∧
    diversity (fun a b => u (e a) (e b)) w = diversity u (fun i => ∑ a with e a = i, w a) := by
  constructor
  · refine ⟨fun a b => h.nonneg _ _, fun a b r hr => ?_⟩
    rw [← h.iff _ _ r hr]
    constructor
    · exact fun hab => Relation.ReflTransGen.lift e (fun _ _ hxy => hxy) hab
    · intro hab
      have key : ∀ y, Joined d r (e a) y → ∀ b, e b = y → Joined (fun a b => d (e a) (e b)) r a b := by
        intro y hy
        induction hy with
        | refl =>
          intro b hb
          exact Relation.ReflTransGen.single (by show d (e a) (e b) ≤ r; rw [hb, h0]; exact hr)
        | tail _ hstep ih =>
          intro b hb
          obtain ⟨c, hc⟩ := he _
          exact (ih c hc).tail (by show d (e c) (e b) ≤ r; rw [hc, hb]; exact hstep)
      exact key _ hab b rfl
  · rw [diversity_eq_mean, diversity_eq_mean]
    unfold mean
    have : ∀ a, meanDist (fun a b => u (e a) (e b)) w a = meanDist u (fun i => ∑ a with e a = i, w a) (e a) :=
      fun a => sum_push e w fun j => u (e a) j
    simp only [this]
    exact sum_push e w _

/-- Component diversity is at most the mean pairwise distance. -/
theorem diversity_mono {u v : ι → ι → ℝ} {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∀ i j, u i j ≤ v i j) :
    diversity u p ≤ diversity v p :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hp i) (hp j))

/-- A mean of values in `[0, 1]` moves by at most the total variation of the weights. -/
theorem mean_diff_le {p q v : ι → ℝ} (hpq : ∑ i, p i = ∑ i, q i) (h0 : ∀ i, 0 ≤ v i) (h1 : ∀ i, v i ≤ 1) :
    |mean p v - mean q v| ≤ 1 / 2 * ∑ i, |p i - q i| := by
  have e : mean p v - mean q v = ∑ i, (p i - q i) * (v i - 1 / 2) := by
    have : ∀ i, (p i - q i) * (v i - 1 / 2) = p i * v i - q i * v i - 1 / 2 * (p i - q i) := fun i => by ring
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hpq]
    unfold mean; ring
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith [h0 i, h1 i]

/-- Theorem 9, general form. `∑ |pᵢ - qᵢ|` is twice the total variation distance. -/
theorem diversity_stability {u u' : ι → ι → ℝ} {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) {c : ℝ}
    (hu : ∀ i j, |u i j - u' i j| ≤ c) (hs : ∀ i j, u' i j = u' j i) (h0 : ∀ i j, 0 ≤ u' i j) (h1 : ∀ i j, u' i j ≤ 1) :
    |diversity u p - diversity u' q| ≤ c + ∑ i, |p i - q i| := by
  have hm : ∀ {r : ι → ℝ}, IsLaw r → (∀ i, 0 ≤ meanDist u' r i) ∧ ∀ i, meanDist u' r i ≤ 1 := fun {r} hr =>
    ⟨fun i => Finset.sum_nonneg fun j _ => mul_nonneg (hr.nonneg j) (h0 i j), fun i => by
      rw [← hr.sum_one]
      exact Finset.sum_le_sum fun j _ => by nlinarith [hr.nonneg j, h1 i j]⟩
  have swap : mean q (meanDist u' p) = mean p (meanDist u' q) := by
    unfold mean meanDist
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs j i]; ring
  have a : |diversity u p - diversity u' p| ≤ c := by
    unfold diversity
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    calc |∑ i, ∑ j, p i * p j * (u i j - u' i j)| ≤ ∑ i, ∑ j, p i * p j * c := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hp.nonneg i) (hp.nonneg j))]
          exact mul_le_mul_of_nonneg_left (hu i j) (mul_nonneg (hp.nonneg i) (hp.nonneg j))
      _ = c := by simp only [← Finset.sum_mul, ← Finset.mul_sum, hp.sum_one]; ring
  have b := mean_diff_le (v := meanDist u' p) (hp.sum_one.trans hq.sum_one.symm) (hm hp).1 (hm hp).2
  have b' := mean_diff_le (v := meanDist u' q) (hp.sum_one.trans hq.sum_one.symm) (hm hq).1 (hm hq).2
  rw [swap] at b
  rw [← diversity_eq_mean] at b b'
  rw [abs_le] at *
  constructor <;> linarith [a.1, a.2, b.1, b.2, b'.1, b'.2]

/-- Theorem 9 for Hellinger dictionaries whose matched models are within `η`. -/
theorem hellinger_diversity_stability {M M' : ι → κ → ℝ} (hM : ∀ i, IsLaw (M i)) (hM' : ∀ i, IsLaw (M' i))
    {u u' : ι → ι → ℝ} (hu : IsScale (fun i j => hell (M i) (M j)) u) (hu' : IsScale (fun i j => hell (M' i) (M' j)) u')
    {p q : ι → ℝ} (hp : IsLaw p) (hq : IsLaw q) {η : ℝ} (hη : 0 ≤ η) (h : ∀ i, hell (M i) (M' i) ≤ η) :
    |diversity u p - diversity u' q| ≤ 2 * η + ∑ i, |p i - q i| := by
  refine diversity_stability hp hq (hu.perturb hu' (by linarith) fun i j => ?_)
    (hu'.symm fun i j => hell_symm _ _) hu'.nonneg fun i j => (hu'.le_dist (fun _ _ => hell_nonneg _ _) i j).trans (hell_le_one _ _)
  have a := hell_triangle (hM i) (hM' i) (hM j)
  have b := hell_triangle (hM' i) (hM' j) (hM j)
  have c := hell_triangle (hM' i) (hM i) (hM' j)
  have d := hell_triangle (hM i) (hM j) (hM' j)
  rw [hell_symm (M' j) (M j)] at b
  rw [hell_symm (M' i) (M i)] at c
  rw [abs_le]; constructor <;> linarith [h i, h j]

/-- Lemma for Theorem 12: scales of related pairs differ by at most the distortion of the correspondence. -/
theorem scale_distortion {dX uX : ι → ι → ℝ} {dY uY : κ → κ → ℝ} (hX : IsScale dX uX) (hY : IsScale dY uY)
    (h0 : ∀ i, dX i i = 0) {R : ι → κ → Prop} (hl : ∀ x, ∃ y, R x y) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (hd : ∀ x y x' y', R x y → R x' y' → dY y y' ≤ dX x x' + ξ) {x x' : ι} {y y' : κ} (h : R x y) (h' : R x' y') :
    uY y y' ≤ uX x x' + ξ := by
  refine (hY.iff y y' _ (add_nonneg (hX.nonneg _ _) hξ)).mp ?_
  have key : ∀ z, Joined dX (uX x x') x z → ∀ w, R z w → Joined dY (uX x x' + ξ) y w := by
    intro z hz
    induction hz with
    | refl =>
      intro w hw
      refine Relation.ReflTransGen.single ?_
      have := hd _ _ _ _ h hw
      rw [h0] at this
      linarith [hX.nonneg x x']
    | tail _ hstep ih =>
      intro w hw
      obtain ⟨v, hv⟩ := hl _
      exact (ih v hv).tail (by have := hd _ _ _ _ hv hw; linarith)
  exact key _ (hX.joined x x') _ h'

/-- Theorem 12: diversity under a change of dictionary. `Γ` couples the weights and gives the related pairs mass at
least `1 - ζ`. -/
theorem dictionary_replacement {dX uX : ι → ι → ℝ} {dY uY : κ → κ → ℝ} (hX : IsScale dX uX) (hY : IsScale dY uY)
    (hX0 : ∀ i, dX i i = 0) (hY0 : ∀ i, dY i i = 0) (hX1 : ∀ i j, uX i j ≤ 1) (hY1 : ∀ i j, uY i j ≤ 1)
    {R : ι × κ → Prop} [DecidablePred R] (hl : ∀ x, ∃ y, R (x, y)) (hr : ∀ y, ∃ x, R (x, y)) {ξ ζ : ℝ} (hξ : 0 ≤ ξ)
    (hd : ∀ a b, R a → R b → |dX a.1 b.1 - dY a.2 b.2| ≤ ξ) {Γ : ι × κ → ℝ} (hΓ : IsLaw Γ)
    {p : ι → ℝ} {q : κ → ℝ} (hp : ∀ x, ∑ y, Γ (x, y) = p x) (hq : ∀ y, ∑ x, Γ (x, y) = q y)
    (hζ1 : ζ ≤ 1) (hm : 1 - ζ ≤ ∑ a, if R a then Γ a else 0) :
    |diversity uX p - diversity uY q| ≤ ξ + 2 * ζ - ζ ^ 2 := by
  have hdiff : ∀ a b, R a → R b → |uX a.1 b.1 - uY a.2 b.2| ≤ ξ := by
    intro a b ha hb
    rw [abs_sub_le_iff]
    constructor
    · have := scale_distortion hY hX hY0 (R := fun y x => R (x, y)) hr hξ
        (fun y x y' x' h h' => by have := (abs_le.mp (hd _ _ h h')).2; simp only at this; linarith) ha hb
      linarith
    · have := scale_distortion hX hY hX0 (R := fun x y => R (x, y)) hl hξ
        (fun x y x' y' h h' => by have := (abs_le.mp (hd _ _ h h')).1; simp only at this; linarith) ha hb
      linarith
  have eX : diversity uX p = ∑ a, ∑ b, Γ a * Γ b * uX a.1 b.1 := by
    unfold diversity
    simp only [Fintype.sum_prod_type, ← hp, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset κ)) (t := (Finset.univ : Finset ι))]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have eY : diversity uY q = ∑ a, ∑ b, Γ a * Γ b * uY a.2 b.2 := by
    unfold diversity
    simp only [Fintype.sum_prod_type_right, ← hq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset ι)) (t := (Finset.univ : Finset κ))]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
  set m := ∑ a, if R a then Γ a else 0
  have bound : ∀ a b, |Γ a * Γ b * uX a.1 b.1 - Γ a * Γ b * uY a.2 b.2|
      ≤ Γ a * Γ b * ξ + (Γ a * Γ b - (if R a then Γ a else 0) * (if R b then Γ b else 0)) := by
    intro a b
    have hg := mul_nonneg (hΓ.nonneg a) (hΓ.nonneg b)
    rw [← mul_sub, abs_mul, abs_of_nonneg hg]
    have hone : |uX a.1 b.1 - uY a.2 b.2| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hX.nonneg a.1 b.1, hY.nonneg a.2 b.2, hX1 a.1 b.1, hY1 a.2 b.2]
    by_cases ha : R a
    · by_cases hb : R b
      · rw [if_pos ha, if_pos hb]; nlinarith [mul_le_mul_of_nonneg_left (hdiff a b ha hb) hg]
      · rw [if_neg hb]; nlinarith [mul_le_mul_of_nonneg_left hone hg, mul_nonneg hg hξ]
    · rw [if_neg ha]; nlinarith [mul_le_mul_of_nonneg_left hone hg, mul_nonneg hg hξ]
  have total : ∑ a, ∑ b, (Γ a * Γ b * ξ + (Γ a * Γ b - (if R a then Γ a else 0) * (if R b then Γ b else 0)))
      = ξ + (1 - m * m) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hΓ.sum_one]
    ring
  calc |diversity uX p - diversity uY q|
      = |∑ a, ∑ b, (Γ a * Γ b * uX a.1 b.1 - Γ a * Γ b * uY a.2 b.2)| := by
        rw [eX, eY]; simp only [Finset.sum_sub_distrib]
    _ ≤ ∑ a, ∑ b, (Γ a * Γ b * ξ + (Γ a * Γ b - (if R a then Γ a else 0) * (if R b then Γ b else 0))) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => bound a b))
    _ = ξ + (1 - m * m) := total
    _ ≤ ξ + 2 * ζ - ζ ^ 2 := by nlinarith

end Landscapes
