import Landscapes.Merge
import Landscapes.Risk
import Landscapes.Threshold
import Landscapes.Feedback

/-! Points raised by the ninth review: why single linkage, the range of diversity, what averaging can gain, and which
linear event bound is best. -/

open Finset Filter Topology

namespace Landscapes

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The connection scale is the largest ultrametric that lies below the distance. A review calls it the smallest one
above. -/
theorem largest_ultrametric {d u v : ι → ι → ℝ} (hu : IsScale d u) (hv0 : ∀ i, v i i = 0)
    (hult : ∀ i j l, v i j ≤ max (v i l) (v l j)) (hle : ∀ i j, v i j ≤ d i j) (i j : ι) : v i j ≤ u i j := by
  have key : ∀ k, Joined d (u i j) i k → v i k ≤ u i j := by
    intro k hk
    induction hk with
    | refl => rw [hv0]; exact hu.nonneg i j
    | tail _ hs ih => exact (hult _ _ _).trans (max_le ih ((hle _ _).trans hs))
  exact key j (hu.joined i j)

/-- Splitting a model into `n` equal copies raises label entropy by `π log n`. Diversity does not change
(`duplicate_invariance`). -/
theorem entropy_of_split {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 0 < n) :
    -∑ _i : Fin n, q / n * Real.log (q / n) = -(q * Real.log q) + q * Real.log n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.log_div hq.ne' hn'.ne']
  field_simp; ring

/-- Diversity of `K` models is at most `1 - 1/K`. -/
theorem diversity_le [Nonempty ι] [DecidableEq ι] {u : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ u i j) (hd : ∀ i, u i i = 0)
    (h1 : ∀ i j, u i j ≤ 1) {p : ι → ℝ} (hp : IsLaw p) : diversity u p ≤ 1 - 1 / Fintype.card ι := by
  have hK : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have a := (diversity_bounds h0 hd zero_le_one h1 hp (Classical.arbitrary ι)).2.1
  have b := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := p)
  rw [hp.sum_one, Finset.card_univ] at b
  have c : 1 / (Fintype.card ι : ℝ) ≤ ∑ i, p i ^ 2 := by rw [div_le_iff₀ hK]; linarith
  linarith

/-- Equal weights on models at mutual distance one attain the limit. -/
theorem diversity_max [Nonempty ι] [DecidableEq ι] :
    diversity (fun i j : ι => if i = j then 0 else 1) (fun _ => 1 / (Fintype.card ι : ℝ)) = 1 - 1 / Fintype.card ι := by
  have hK : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hterm : ∀ i j : ι, 1 / (Fintype.card ι : ℝ) * (1 / Fintype.card ι) * (if i = j then 0 else 1)
      = 1 / (Fintype.card ι : ℝ) * (1 / Fintype.card ι) - if i = j then 1 / (Fintype.card ι : ℝ) * (1 / Fintype.card ι) else 0 :=
    fun i j => by split_ifs <;> ring
  unfold diversity
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Two models at distance `d`, and three of which the first two are close and the third is far. -/
theorem two_models (q d : ℝ) : diversity (![![0, d], ![d, 0]] : Fin 2 → Fin 2 → ℝ) ![q, 1 - q] = 2 * d * q * (1 - q) := by
  simp [diversity, Fin.sum_univ_two]; ring

theorem three_models (a b x y z : ℝ) :
    diversity (![![0, a, b], ![a, 0, b], ![b, b, 0]] : Fin 3 → Fin 3 → ℝ) ![x, y, z] = 2 * a * x * y + 2 * b * z * (x + y) := by
  simp [diversity, Fin.sum_univ_three]; ring

/-- A review says that a leader's weight can tend to one while diversity stays away from zero. It cannot. -/
theorem diversity_vanishes [DecidableEq ι] {u : ι → ι → ℝ} (h0 : ∀ i j, 0 ≤ u i j) (hd : ∀ i, u i i = 0)
    (h1 : ∀ i j, u i j ≤ 1) {p : ℕ → ι → ℝ} (hp : ∀ n, IsLaw (p n)) {k : ι} (hk : Tendsto (fun n => p n k) atTop (𝓝 1)) :
    Tendsto (fun n => diversity u (p n)) atTop (𝓝 0) := by
  have hb := fun n => diversity_bounds h0 hd zero_le_one h1 (hp n) k
  have hlim : Tendsto (fun n => 2 * 1 * (1 - p n k)) atTop (𝓝 0) := by
    have := (hk.const_sub 1).const_mul (2 * 1)
    simpa using this
  exact squeeze_zero (fun n => (hb n).1) (fun n => (hb n).2.1.trans (hb n).2.2) hlim

/-- A review expects the threshold of Theorem 11 to be near one for an isolated leader. When the leader is equally far
from all others, however far, the threshold is one half. -/
theorem isolated_leader [Nonempty ι] [DecidableEq ι] {u : ι → ι → ℝ} {p z : ι → ℝ} {k : ι} {b : ℝ}
    (hdiag : ∀ i, u i i = 0) (hsymm : ∀ i j, u i j = u j i) (hult : ∀ i j l, u i j ≤ max (u i l) (u l j))
    (hb : 0 < b) (hk : ∀ j, j ≠ k → u k j = b) (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hz : ∀ j, j ≠ k → z j < z k)
    (hne : ∃ j, j ≠ k) (hthr : 1 / 2 ≤ p k) : StrictAntiOn (fun s => diversity u (tilt p z s)) (Set.Icc 0 1) :=
  leader_threshold hdiag hsymm hult hb (fun j hj => (hk j hj).ge) (fun j hj => (hk j hj).le) hp h1 hz hne (by
    have : b / (b + b) = 1 / 2 := by field_simp; ring
    rw [this]; exact hthr)

/-- The log-score floor of Proposition 6 is at least `2 D²`. -/
theorem floor_quadratic {D : ℝ} (h : D ^ 2 < 1) : 2 * D ^ 2 ≤ -2 * Real.log (1 - D ^ 2) := by
  have := Real.log_le_sub_one_of_pos (show 0 < 1 - D ^ 2 by linarith)
  linarith

/-! ### Averaging -/

/-- The pooled forecast. -/
def pool (w : ι → ℝ) (M : ι → κ → ℝ) (x : κ) : ℝ := ∑ i, w i * M i x

theorem pool_isLaw {w : ι → ℝ} (hw : IsLaw w) {M : ι → κ → ℝ} (hM : ∀ i, IsLaw (M i)) : IsLaw (pool w M) where
  nonneg x := Finset.sum_nonneg fun i _ => mul_nonneg (hw.nonneg i) ((hM i).nonneg x)
  sum_one := by
    unfold pool
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hM _).sum_one, mul_one, hw.sum_one]

/-- Squared Hellinger distance is convex under pooling. -/
theorem hellSq_pool {w : ι → ℝ} (hw : IsLaw w) {M : ι → κ → ℝ} (hM : ∀ i, IsLaw (M i)) {R : κ → ℝ} (hR : IsLaw R) :
    hellSq (pool w M) R ≤ ∑ i, w i * hellSq (M i) R := by
  have h : ∑ i, w i * affinity (M i) R ≤ affinity (pool w M) R := by
    unfold affinity
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    have hj := Real.strictConcaveOn_sqrt.concaveOn.le_map_sum (t := Finset.univ) (w := w) (p := fun i => M i x * R x)
      (fun i _ => hw.nonneg i) hw.sum_one (fun i _ => Set.mem_Ici.mpr (mul_nonneg ((hM i).nonneg x) (hR.nonneg x)))
    simp only [smul_eq_mul] at hj
    refine hj.trans (le_of_eq ?_)
    congr 1
    unfold pool
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e : ∑ i, w i * hellSq (M i) R = 1 - ∑ i, w i * affinity (M i) R := by
    unfold hellSq
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw.sum_one]
  rw [e]; unfold hellSq; linarith

/-- Proposition 18, second part: pooling cannot bring the forecast closer to the truth `P`, compared with the average
model, by more than the root mean squared distance between two draws. -/
theorem pooling_gain {w : ι → ℝ} (hw : IsLaw w) {M : ι → κ → ℝ} (hM : ∀ i, IsLaw (M i)) {P : κ → ℝ} (hP : IsLaw P) :
    ∑ i, w i * hell P (M i) - hell P (pool w M) ≤ √(∑ i, ∑ j, w i * w j * hellSq (M i) (M j)) := by
  have hL := pool_isLaw hw hM
  have h1 : ∑ i, w i * hell P (M i) ≤ hell P (pool w M) + ∑ i, w i * hell (pool w M) (M i) := by
    have : hell P (pool w M) = ∑ i, w i * hell P (pool w M) := by rw [← Finset.sum_mul, hw.sum_one, one_mul]
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hell_triangle hP hL (hM i)) (hw.nonneg i)
  have h2 : (∑ i, w i * hell (pool w M) (M i)) ^ 2 ≤ ∑ i, w i * hell (pool w M) (M i) ^ 2 := by
    have := pooling_identity w (fun i => hell (pool w M) (M i)) hw.sum_one
    have hnn : 0 ≤ 1 / 2 * ∑ i, ∑ j, w i * w j * (hell (pool w M) (M i) - hell (pool w M) (M j)) ^ 2 :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (hw.nonneg i) (hw.nonneg j)) (sq_nonneg _))
    linarith
  have h3 : ∑ i, w i * hell (pool w M) (M i) ^ 2 ≤ ∑ i, ∑ j, w i * w j * hellSq (M i) (M j) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hell_sq hL (hM i)]
    refine (mul_le_mul_of_nonneg_left (hellSq_pool hw hM (hM i)) (hw.nonneg i)).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : hellSq (M j) (M i) = hellSq (M i) (M j) := by unfold hellSq affinity; simp only [mul_comm]
    rw [this]; ring
  have h4 : ∑ i, w i * hell (pool w M) (M i) ≤ √(∑ i, ∑ j, w i * w j * hellSq (M i) (M j)) :=
    Real.le_sqrt_of_sq_le (h2.trans h3)
  linarith

/-- The same limit holds against the best single model, even when the truth is the pooled forecast itself. A review
says that no limit exists in that case. -/
theorem gain_over_best {w : ι → ℝ} (hw : IsLaw w) {M : ι → κ → ℝ} (hM : ∀ i, IsLaw (M i)) {P : κ → ℝ} (hP : IsLaw P) :
    ∃ k, hell P (M k) - hell P (pool w M) ≤ √(diversity (fun i j => hell (M i) (M j)) w) := by
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hw.sum_one
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ (fun i => hell P (M i)) hne
  refine ⟨k, ?_⟩
  have h1 : hell P (M k) ≤ ∑ i, w i * hell P (M i) := by
    calc hell P (M k) = ∑ i, w i * hell P (M k) := by rw [← Finset.sum_mul, hw.sum_one, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hk i hi) (hw.nonneg i)
  have h2 := pooling_gain hw hM hP
  have h3 : √(∑ i, ∑ j, w i * w j * hellSq (M i) (M j)) ≤ √(diversity (fun i j => hell (M i) (M j)) w) := by
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hw.nonneg i) (hw.nonneg j))
    rw [← hell_sq (hM i) (hM j)]
    nlinarith [hell_nonneg (M i) (M j), hell_le_one (M i) (M j)]
  linarith

/-! ### The linear event bound and the stability boundary -/

/-- For the laws `(1/2 + e, 1/2 - e)` and `(1/2 - e, 1/2 + e)` the squared difference in the event equals `h² (2 - h²)`.
The ratio to `h²` tends to two as the laws approach each other, so `√2` is the best constant and small distances, not
large ones, bring the bound close to equality. -/
theorem quadratic_event_bound_attained {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 2) :
    let P : Fin 2 → ℝ := ![1 / 2 + e, 1 / 2 - e]
    let S : Fin 2 → ℝ := ![1 / 2 - e, 1 / 2 + e]
    (P 0 - S 0) ^ 2 = hellSq P S * (2 - hellSq P S) := by
  intro P S
  have ha : affinity P S = 2 * √((1 / 2 + e) * (1 / 2 - e)) := by
    unfold affinity
    rw [Fin.sum_univ_two]
    show √((1 / 2 + e) * (1 / 2 - e)) + √((1 / 2 - e) * (1 / 2 + e)) = _
    rw [mul_comm (1 / 2 - e)]; ring
  have hs : √((1 / 2 + e) * (1 / 2 - e)) ^ 2 = (1 / 2 + e) * (1 / 2 - e) :=
    Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
  show (1 / 2 + e - (1 / 2 - e)) ^ 2 = _
  unfold hellSq
  rw [ha]
  nlinarith

/-- The boundary of Theorem 14 written for `c β`. -/
theorem boundary_form {κ l c β : ℝ} (hl : 0 < l) : (1 - κ) * (1 - l) + c * l * β < 1 ↔ c * β < 1 - κ + κ / l := by
  have e : l * (1 - κ + κ / l) = l - κ * l + κ := by field_simp
  constructor
  · intro h
    have : l * (c * β) < l * (1 - κ + κ / l) := by rw [e]; linarith
    exact lt_of_mul_lt_mul_left this hl.le
  · intro h
    have := mul_lt_mul_of_pos_left h hl
    rw [e] at this; linarith

end Landscapes
