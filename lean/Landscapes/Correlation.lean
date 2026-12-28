import Mathlib

/-! Proposition 19: correlation distance and the mean edge of a spanning tree. -/

open Finset

namespace Landscapes

/-- For unit vectors the squared distance is `2 (1 - ρ)`. -/
theorem correlation_distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖x - y‖ ^ 2 = 2 * (1 - inner ℝ x y) := by
  rw [norm_sub_sq_real, hx, hy]; ring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If all edges have length `c`, so does the mean edge of every spanning tree. -/
theorem equal_edges_mean {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (hV : 2 ≤ Fintype.card V)
    {w : Sym2 V → ℝ} {c : ℝ} (hw : ∀ e ∈ G.edgeFinset, w e = c) :
    (∑ e ∈ G.edgeFinset, w e) / (Fintype.card V - 1) = c := by
  have h : (G.edgeFinset.card : ℝ) + 1 = Fintype.card V := by exact_mod_cast hG.card_edgeFinset
  have h2 : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  rw [Finset.sum_congr rfl hw, Finset.sum_const, nsmul_eq_mul, ← h]
  have : (G.edgeFinset.card : ℝ) ≠ 0 := by intro h0; rw [h0] at h; linarith
  rw [add_sub_cancel_right, mul_div_cancel_left₀ _ this]

/-- If all edges are at most `c`, so is the mean edge. -/
theorem small_edges_mean {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsTree) (hV : 2 ≤ Fintype.card V)
    {w : Sym2 V → ℝ} {c : ℝ} (hw : ∀ e ∈ G.edgeFinset, w e ≤ c) :
    (∑ e ∈ G.edgeFinset, w e) / (Fintype.card V - 1) ≤ c := by
  have h : (G.edgeFinset.card : ℝ) + 1 = Fintype.card V := by exact_mod_cast hG.card_edgeFinset
  have h2 : (2:ℝ) ≤ Fintype.card V := by exact_mod_cast hV
  rw [div_le_iff₀ (by linarith)]
  calc ∑ e ∈ G.edgeFinset, w e ≤ ∑ _e ∈ G.edgeFinset, c := Finset.sum_le_sum hw
    _ = c * (Fintype.card V - 1) := by rw [Finset.sum_const, nsmul_eq_mul, ← h]; ring

end Landscapes
