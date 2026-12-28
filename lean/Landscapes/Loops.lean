import Landscapes.Basic

/-! Section S10.1 and the four-model ring: points on a line have no loops, models can have them. -/

open Finset

namespace Landscapes

/-- On a line, two neighbours to the right of a point are neighbours of each other. -/
theorem line_neighbours_adjacent {x y z r : ℝ} (hy : x ≤ y) (hz : x ≤ z) (h1 : |x - y| ≤ r) (h2 : |x - z| ≤ r) :
    |y - z| ≤ r := by
  rw [abs_le] at *; constructor <;> linarith [h1.1, h2.1]

/-- Every closed walk of points on a line has a point whose two neighbours are adjacent, so no cycle of four or
more points is without a chord. This is the content of "scalar" in the paper: it concerns points on a line. -/
theorem line_cycle_has_chord {n : ℕ} [NeZero n] (v : ZMod n → ℝ) {r : ℝ} (h : ∀ i, |v i - v (i + 1)| ≤ r) :
    ∃ i, |v (i - 1) - v (i + 1)| ≤ r := by
  obtain ⟨i, hi⟩ := Finite.exists_min v
  refine ⟨i, line_neighbours_adjacent (hi _) (hi _) ?_ (h i)⟩
  have := h (i - 1)
  rwa [sub_add_cancel, abs_sub_comm] at this

/-- The four models of the ring: two independent binary outcomes with success probability .3 or .7. -/
def R0 : Fin 4 → ℝ := ![0.09, 0.21, 0.21, 0.49]
def R1 : Fin 4 → ℝ := ![0.21, 0.09, 0.49, 0.21]
def R2 : Fin 4 → ℝ := ![0.49, 0.21, 0.21, 0.09]
def R3 : Fin 4 → ℝ := ![0.21, 0.49, 0.09, 0.21]

theorem aff4 (a b c d e f g h : ℝ) :
    affinity ![a, b, c, d] ![e, f, g, h] = √(a * e) + √(b * f) + √(c * g) + √(d * h) := by
  unfold affinity; rw [Fin.sum_univ_four]; rfl

theorem s1 : √((0.09:ℝ) * 0.21) = 0.3 * √0.21 := by
  rw [show (0.09:ℝ) = 0.3 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
theorem s2 : √((0.49:ℝ) * 0.21) = 0.7 * √0.21 := by
  rw [show (0.49:ℝ) = 0.7 ^ 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
theorem s1' : √((0.21:ℝ) * 0.09) = 0.3 * √0.21 := by rw [mul_comm, s1]
theorem s2' : √((0.21:ℝ) * 0.49) = 0.7 * √0.21 := by rw [mul_comm, s2]
theorem s3 : √((0.09:ℝ) * 0.49) = 0.21 := by
  rw [show (0.09:ℝ) * 0.49 = 0.21 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
theorem s3' : √((0.49:ℝ) * 0.09) = 0.21 := by rw [mul_comm, s3]
theorem s4 : √((0.21:ℝ) * 0.21) = 0.21 := Real.sqrt_mul_self (by norm_num)
theorem root_lower : (0.45:ℝ) ≤ √0.21 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num

/-- At `δ = .35` the graph is exactly the ring `0-1-2-3-0`: neighbours are joined, opposite models are not. -/
theorem ring_edges :
    (hellSq R0 R1 ≤ 0.35 ^ 2 ∧ hellSq R1 R2 ≤ 0.35 ^ 2 ∧ hellSq R2 R3 ≤ 0.35 ^ 2 ∧ hellSq R3 R0 ≤ 0.35 ^ 2) ∧
    (0.35 ^ 2 < hellSq R0 R2 ∧ 0.35 ^ 2 < hellSq R1 R3) := by
  have h := root_lower
  unfold hellSq R0 R1 R2 R3
  simp only [aff4, s1, s2, s1', s2', s3, s3', s4]
  generalize √(0.21:ℝ) = q at *
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> norm_num at * <;> linarith

/-- All four models are equally adequate for the uniform law, so they enter the adequacy filtration together. -/
theorem ring_same_adequacy :
    let P : Fin 4 → ℝ := ![0.25, 0.25, 0.25, 0.25]
    hellSq P R0 = hellSq P R1 ∧ hellSq P R1 = hellSq P R2 ∧ hellSq P R2 = hellSq P R3 := by
  unfold hellSq R0 R1 R2 R3
  simp only [aff4]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Any three of the four models contain an opposite pair, so the complex has no triangle. -/
theorem ring_no_triangle : ∀ s : Finset (Fin 4), s.card = 3 → ({0, 2} ⊆ s ∨ {1, 3} ⊆ s) := by decide

/-- Boundary map of the ring over the field with two elements: edge `i` joins vertices `i` and `i + 1`. -/
def ringBoundary (c : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 := fun v => c v + c (v - 1)

/-- The sum of the four edges is a cycle and is not zero. With no triangles nothing can fill it, so the adequacy
filtration has a degree-one class. A review claims this is impossible. -/
theorem ring_has_loop : ringBoundary (fun _ => 1) = 0 ∧ (fun _ => 1 : Fin 4 → ZMod 2) ≠ 0 := by
  constructor
  · funext v; fin_cases v <;> decide
  · decide

end Landscapes
