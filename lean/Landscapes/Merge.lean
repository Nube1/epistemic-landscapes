import Landscapes.Scale

/-! Theorem 10: the merge identity. A run starts with every model alone and merges two components at a time. -/

open Finset

namespace Landscapes

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- Diversity counted only over pairs that already share a component. -/
def within (u : ι → ι → ℝ) (p : ι → ℝ) (c : ι → κ) : ℝ := ∑ i, ∑ j, p i * p j * u i j * (if c i = c j then 1 else 0)

/-- Weight of a component. -/
def mass (p : ι → ℝ) (c : ι → κ) (A : κ) : ℝ := ∑ i, if c i = A then p i else 0

/-- Component `B` is renamed `A`. -/
def join (c : ι → κ) (A B : κ) : ι → κ := fun i => if c i = B then A else c i

/-- One merger at length `e` adds `2 e m_A m_B`. -/
theorem merge_step {u : ι → ι → ℝ} (hs : ∀ i j, u i j = u j i) (p : ι → ℝ) (c : ι → κ) {A B : κ} (hAB : A ≠ B) {e : ℝ}
    (he : ∀ i j, c i = A → c j = B → u i j = e) :
    within u p (join c A B) = within u p c + 2 * (e * mass p c A * mass p c B) := by
  have hterm : ∀ i j, p i * p j * u i j * (if join c A B i = join c A B j then (1:ℝ) else 0)
      = p i * p j * u i j * (if c i = c j then 1 else 0)
        + (e * ((if c i = A then p i else 0) * (if c j = B then p j else 0))
          + e * ((if c i = B then p i else 0) * (if c j = A then p j else 0))) := by
    intro i j
    have h1 := he i j
    have h2 := he j i
    rw [hs j i] at h2
    unfold join
    by_cases a : c i = A <;> by_cases b : c i = B <;> by_cases a' : c j = A <;> by_cases b' : c j = B <;>
      simp_all [Ne.symm, eq_comm] <;> try ring
  unfold within
  simp only [hterm, Finset.sum_add_distrib]
  have e1 : ∀ X Y : κ, ∑ i, ∑ j, e * ((if c i = X then p i else 0) * (if c j = Y then p j else 0)) = e * mass p c X * mass p c Y := by
    intro X Y
    unfold mass
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [e1, e1]; ring

/-- A run of Kruskal's algorithm: the components reached and the sum of `e m_A m_B` over the mergers so far. At each
merger every cross pair first connects at the length of the merging edge. -/
inductive Run (u : ι → ι → ℝ) (p : ι → ℝ) (c₀ : ι → κ) : (ι → κ) → ℝ → Prop
  | start : Run u p c₀ c₀ 0
  | merge {c : ι → κ} {t e : ℝ} {A B : κ} (h : Run u p c₀ c t) (hAB : A ≠ B)
      (he : ∀ i j, c i = A → c j = B → u i j = e) : Run u p c₀ (join c A B) (t + e * mass p c A * mass p c B)

/-- Theorem 10: when the run ends with one component, diversity is `2 ∑ e m_A m_B`. The left side does not mention the
run, so every order of tied edges gives the same sum. -/
theorem merge_identity {d u : ι → ι → ℝ} (hu : IsScale d u) (hs : ∀ i j, d i j = d j i) {p : ι → ℝ} {c₀ c : ι → κ}
    (h₀ : Function.Injective c₀) {t : ℝ} (h : Run u p c₀ c t) (hend : ∀ i j, c i = c j) : diversity u p = 2 * t := by
  have key : within u p c = 2 * t := by
    clear hend
    induction h with
    | start =>
      unfold within
      rw [mul_zero]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : c₀ i = c₀ j
      · rw [h₀ hij, hu.diag]; simp
      · rw [if_neg hij, mul_zero]
    | merge _ hAB he ih => rw [merge_step (hu.symm hs) p _ hAB he, ih]; ring
  rw [← key]
  unfold within diversity
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [if_pos (hend i j), mul_one]

/-- What Kruskal's algorithm guarantees at a merger: members of a component are joined within `e`, an edge of length
`e` links the two components, and nothing shorter does. Then every cross pair has connection scale `e`. -/
theorem cross_pairs_scale {d u : ι → ι → ℝ} (hu : IsScale d u) {e : ℝ} (he : 0 ≤ e) {i j a b : ι}
    (hia : Joined d e i a) (hab : d a b ≤ e) (hbj : Joined d e b j) (hno : ∀ r, 0 ≤ r → r < e → ¬ Joined d r i j) :
    u i j = e := by
  refine le_antisymm ((hu.iff i j e he).mp ((hia.tail hab).trans hbj)) ?_
  by_contra hlt
  push_neg at hlt
  exact hno _ (hu.nonneg i j) hlt (hu.joined i j)

/-- The bounds of Theorem 10. -/
theorem diversity_bounds [DecidableEq ι] {u : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ u i j) (hd : ∀ i, u i i = 0) {m : ℝ}
    (hm : 0 ≤ m) (h1 : ∀ i j, u i j ≤ m) {p : ι → ℝ} (hp : IsLaw p) (k : ι) :
    0 ≤ diversity u p ∧ diversity u p ≤ m * (1 - ∑ i, p i ^ 2) ∧ m * (1 - ∑ i, p i ^ 2) ≤ 2 * m * (1 - p k) := by
  refine ⟨Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hp.nonneg i) (hp.nonneg j)) (h0 i j), ?_, ?_⟩
  · have hterm : ∀ i j, p i * p j * u i j ≤ m * (p i * p j) - (if i = j then m * p i ^ 2 else 0) := by
      intro i j
      by_cases h : i = j
      · subst h; rw [hd, if_pos rfl]; nlinarith
      · rw [if_neg h, sub_zero, mul_comm m]
        exact mul_le_mul_of_nonneg_left (h1 i j) (mul_nonneg (hp.nonneg i) (hp.nonneg j))
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j).trans (le_of_eq ?_)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hp.sum_one, mul_one, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    ring
  · have hk : p k ^ 2 ≤ ∑ i, p i ^ 2 := Finset.single_le_sum (f := fun i => p i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
    have : 1 - ∑ i, p i ^ 2 ≤ 2 * (1 - p k) := by nlinarith [sq_nonneg (1 - p k)]
    nlinarith

end Landscapes
