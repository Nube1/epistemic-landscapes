import Landscapes.Selection
import Landscapes.Layers

/-! Theorem 11, second and third parts: the weight at which a leader's gain must lower diversity, and the exact
change in one finite step. -/

open Finset

namespace Landscapes

variable {ι : Type*} [Fintype ι]

theorem double_sum (A B : ι → ℝ) : ∑ l, ∑ m, A l * B m = (∑ l, A l) * ∑ m, B m :=
  (Finset.sum_mul_sum _ _ _ _).symm

/-- The arithmetic of the next result. -/
theorem far_arith {D x y w a b c σ Φ : ℝ} (hx0 : 0 < x) (hb0 : 0 < b) (hy0 : 0 ≤ y) (hσ0 : 0 ≤ σ)
    (hmass : y + w + x = 1) (hc0 : a ≤ c) (hcb : c ≤ b) (hthr : b * (1 - x) < a * x) (hΦb : Φ ≤ w * b) (hw0 : 0 ≤ w)
    (hD : D ≤ 2 * (y * σ) + 2 * (y * Φ) + b * (w * w) + 2 * (x * (c * y + Φ))) : D < x * c + σ + Φ := by
  have hR : b * (y + w) < c * x := by
    have : y + w = 1 - x := by linarith
    rw [this]; exact hthr.trans_le (mul_le_mul_of_nonneg_right hc0 hx0.le)
  have hhalf : y + w < x := by
    by_contra hcon
    push_neg at hcon
    have := mul_le_mul hcb hcon hx0.le hb0.le
    linarith
  have hy2 : 2 * y < 1 := by linarith
  have s1 : 2 * (y * σ) ≤ σ := by nlinarith
  have s2 : (2 * x + 2 * y - 1) * Φ ≤ (2 * x + 2 * y - 1) * (w * b) := mul_le_mul_of_nonneg_left hΦb (by linarith)
  have s3 : b * (y + w) * (1 - 2 * y) < c * x * (1 - 2 * y) := mul_lt_mul_of_pos_right hR (by linarith)
  have s4 : b * (w * (x + y)) ≤ b * ((y + w) * (1 - 2 * y)) := by
    refine mul_le_mul_of_nonneg_left ?_ hb0.le
    have hx : x = 1 - y - w := by linarith
    have : (y + w) * (1 - 2 * y) - w * (x + y) = y * (1 - 2 * (y + w)) + w ^ 2 := by rw [hx]; ring
    have h5 : 0 ≤ y * (1 - 2 * (y + w)) := mul_nonneg hy0 (by linarith)
    nlinarith [sq_nonneg w]
  have s5 : (2 * x + 2 * y - 1) * (w * b) + b * (w * w) = b * (w * (x + y)) := by
    have hx : x = 1 - y - w := by linarith
    rw [hx]; ring
  nlinarith

set_option maxHeartbeats 2000000 in
/-- If the leader `k` has weight above `b / (a + b)`, every competitor is farther from a random draw than two random
draws are from one another. Here `a` and `b` bound the distances from the leader. -/
theorem competitor_far [DecidableEq ι] {u : ι → ι → ℝ} {p : ι → ℝ} {k j : ι} {a b : ℝ}
    (hdiag : ∀ i, u i i = 0) (hsymm : ∀ i j, u i j = u j i) (hult : ∀ i j l, u i j ≤ max (u i l) (u l j))
    (ha : 0 < a) (hlo : ∀ j, j ≠ k → a ≤ u k j) (hhi : ∀ j, j ≠ k → u k j ≤ b)
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hj : j ≠ k) (hthr : b * (1 - p k) < a * p k) :
    diversity u p < meanDist u p j := by
  have hab : a ≤ b := (hlo j hj).trans (hhi j hj)
  have hb0 : 0 < b := ha.trans_le hab
  have hnn : ∀ i l, 0 ≤ u i l := by
    intro i l
    have := hult i i l
    rwa [hdiag i, hsymm l i, max_self] at this
  have hkb : ∀ i, u k i ≤ b := by
    intro i
    by_cases h : i = k
    · rw [h, hdiag]; exact hb0.le
    · exact hhi i h
  set c := u k j with hc
  have hc0 : a ≤ c := hlo j hj
  set t : ι → ℝ := fun m => u j m with ht
  have htb : ∀ m, t m ≤ b := fun m => (hult j m k).trans (max_le (by rw [hsymm]; exact hkb j) (hkb m))
  have ht0 : ∀ m, 0 ≤ t m := fun m => hnn j m
  -- weights of the competitors that are nearer to `j` than the leader is, and of the others
  let N : ι → ℝ := fun i => if i = k then 0 else if t i ≤ c then p i else 0
  let F : ι → ℝ := fun i => if i = k then 0 else if t i ≤ c then 0 else p i
  let e : ι → ℝ := fun i => if i = k then p k else 0
  have hN0 : ∀ i, 0 ≤ N i := fun i => by simp only [N]; split_ifs <;> first | exact le_rfl | exact (hp i).le
  have hF0 : ∀ i, 0 ≤ F i := fun i => by simp only [F]; split_ifs <;> first | exact le_rfl | exact (hp i).le
  have hsplit : ∀ i, p i = N i + F i + e i := fun i => by
    simp only [N, F, e]
    by_cases h : i = k
    · simp [h]
    · by_cases h' : t i ≤ c <;> simp [h, h']
  set y := ∑ i, N i with hy
  set w := ∑ i, F i with hw
  set σ := ∑ i, N i * t i with hσ
  set Φ := ∑ i, F i * t i with hΦ
  have he : ∑ i, e i = p k := by simp [e]
  have hmass : y + w + p k = 1 := by
    rw [hy, hw, ← he, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← h1]
    exact Finset.sum_congr rfl fun i _ => (hsplit i).symm
  have hy0 : 0 ≤ y := Finset.sum_nonneg fun i _ => hN0 i
  have hw0 : 0 ≤ w := Finset.sum_nonneg fun i _ => hF0 i
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun i _ => mul_nonneg (hN0 i) (ht0 i)
  have hΦb : Φ ≤ w * b := by
    rw [hw, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (htb i) (hF0 i)
  have hv : meanDist u p j = p k * c + σ + Φ := by
    have : ∀ i, p i * u j i = N i * t i + F i * t i + e i * c := fun i => by
      show p i * t i = _
      by_cases h : i = k
      · have : t i = c := by rw [h]; exact hsymm j k
        rw [this, hsplit i]; ring
      · have : e i = 0 := by simp [e, h]
        rw [hsplit i, this]; ring
    unfold meanDist
    simp only [this, Finset.sum_add_distrib, ← Finset.sum_mul, he]
    ring
  -- bound every ordered pair
  have hpair : ∀ l m, p l * p m * u l m ≤ N l * t l * N m + N l * (N m * t m) + N l * (F m * t m) + F l * t l * N m
      + b * F l * F m + (c * N l + F l * t l) * e m + e l * (c * N m + F m * t m) := by
    intro l m
    have hmax : ∀ l m, u l m ≤ max (t l) (t m) := fun l m => by
      have := hult l m j; rwa [hsymm l j] at this
    have hkm : ∀ m, u k m ≤ max c (t m) := fun m => hult k m j
    have hpp : 0 ≤ p l * p m := mul_nonneg (hp l).le (hp m).le
    by_cases hl : l = k
    · by_cases hm : m = k
      · rw [hl, hm, hdiag]; simp [N, F, e]
      · have h2 := hkm m
        by_cases hmt : t m ≤ c
        · rw [max_eq_left hmt] at h2
          simp only [N, F, e, hl, hm, hmt, if_true, if_false]
          rw [hl] at hpp
          nlinarith [mul_le_mul_of_nonneg_left h2 hpp]
        · rw [max_eq_right (not_le.mp hmt).le] at h2
          simp only [N, F, e, hl, hm, hmt, if_true, if_false]
          rw [hl] at hpp
          nlinarith [mul_le_mul_of_nonneg_left h2 hpp]
    · by_cases hm : m = k
      · have h2 := hkm l
        rw [hsymm k l] at h2
        by_cases hlt : t l ≤ c
        · rw [max_eq_left hlt] at h2
          simp only [N, F, e, hl, hm, hlt, if_true, if_false]
          rw [hm] at hpp
          nlinarith [mul_le_mul_of_nonneg_left h2 hpp]
        · rw [max_eq_right (not_le.mp hlt).le] at h2
          simp only [N, F, e, hl, hm, hlt, if_true, if_false]
          rw [hm] at hpp
          nlinarith [mul_le_mul_of_nonneg_left h2 hpp]
      · have h2 := hmax l m
        by_cases hlt : t l ≤ c <;> by_cases hmt : t m ≤ c
        · have h3 : u l m ≤ t l + t m := h2.trans (max_le (by linarith [ht0 m]) (by linarith [ht0 l]))
          simp only [N, F, e, hl, hm, hlt, hmt, if_true, if_false]
          nlinarith [mul_le_mul_of_nonneg_left h3 hpp]
        · rw [max_eq_right (hlt.trans (not_le.mp hmt).le)] at h2
          simp only [N, F, e, hl, hm, hlt, hmt, if_true, if_false]
          nlinarith [mul_le_mul_of_nonneg_left h2 hpp]
        · rw [max_eq_left (hmt.trans (not_le.mp hlt).le)] at h2
          simp only [N, F, e, hl, hm, hlt, hmt, if_true, if_false]
          nlinarith [mul_le_mul_of_nonneg_left h2 hpp]
        · have h3 : u l m ≤ b := h2.trans (max_le (htb l) (htb m))
          simp only [N, F, e, hl, hm, hlt, hmt, if_true, if_false]
          nlinarith [mul_le_mul_of_nonneg_left h3 hpp]
  have hD : diversity u p ≤ 2 * (y * σ) + 2 * (y * Φ) + b * (w * w) + 2 * (p k * (c * y + Φ)) := by
    refine (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun m _ => hpair l m).trans (le_of_eq ?_)
    have e1 : ∑ l, b * F l = b * w := by rw [← Finset.mul_sum]
    have e2 : ∑ l, (c * N l + F l * t l) = c * y + Φ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib, double_sum] at *
    rw [e1, e2, he]
    ring
  rw [hv]
  exact far_arith (hp k) hb0 hy0 hσ0 hmass hc0 (hkb j) hthr hΦb hw0 hD

/-- When every competitor is farther from a random draw than average, a gain by the leader over all of them has
negative covariance with distance. -/
theorem cov_neg_of_far {v p z : ι → ℝ} {k : ι} (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1)
    (hz : ∀ j, j ≠ k → z j < z k) (hne : ∃ j, j ≠ k) (hv : ∀ j, j ≠ k → mean p v < v j) : cov p z v < 0 := by
  obtain ⟨j0, hj0⟩ := hne
  have e : cov p z v = ∑ i, p i * (z i - z k) * (v i - mean p v) := by
    have hexp : ∀ i, p i * (z i - z k) * (v i - mean p v)
        = p i * (z i * v i) - z k * (p i * v i) - mean p v * (p i * z i) + z k * mean p v * p i := fun i => by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1]
    rw [cov_eq]
    simp only [mean]
    ring
  rw [e]
  refine Finset.sum_neg' (fun i _ => ?_) ⟨j0, Finset.mem_univ j0, ?_⟩
  · by_cases h : i = k
    · rw [h]; simp
    · exact (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hp i) (sub_neg.mpr (hz i h))) (sub_pos.mpr (hv i h))).le
  · exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (hp j0) (sub_neg.mpr (hz j0 hj0))) (sub_pos.mpr (hv j0 hj0))

theorem leader_weight_strict [Nonempty ι] {p z : ι → ℝ} (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) {k : ι}
    (hz : ∀ j, j ≠ k → z j < z k) (hne : ∃ j, j ≠ k) {s : ℝ} (hs : 0 < s) : p k < tilt p z s k := by
  obtain ⟨j0, hj0⟩ := hne
  unfold tilt
  rw [lt_div_iff₀ (partition_pos hp z s)]
  refine mul_lt_mul_of_pos_left ?_ (hp k)
  calc ∑ j, p j * Real.exp (s * z j) < ∑ j, p j * Real.exp (s * z k) := by
        refine Finset.sum_lt_sum (fun j _ => ?_) ⟨j0, Finset.mem_univ j0, ?_⟩
        · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hs.le)) (hp j).le
          by_cases h : j = k
          · rw [h]
          · exact (hz j h).le
        · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (hz j0 hj0) hs)) (hp j0)
    _ = Real.exp (s * z k) := by rw [← Finset.sum_mul, h1, one_mul]

/-- Theorem 11, second part: when the leader holds at least `b / (a + b)`, diversity falls on the whole path. -/
theorem leader_threshold [Nonempty ι] [DecidableEq ι] {u : ι → ι → ℝ} {p z : ι → ℝ} {k : ι} {a b : ℝ}
    (hdiag : ∀ i, u i i = 0) (hsymm : ∀ i j, u i j = u j i) (hult : ∀ i j l, u i j ≤ max (u i l) (u l j))
    (ha : 0 < a) (hlo : ∀ j, j ≠ k → a ≤ u k j) (hhi : ∀ j, j ≠ k → u k j ≤ b)
    (hp : ∀ i, 0 < p i) (h1 : ∑ i, p i = 1) (hz : ∀ j, j ≠ k → z j < z k) (hne : ∃ j, j ≠ k)
    (hthr : b / (a + b) ≤ p k) :
    StrictAntiOn (fun s => diversity u (tilt p z s)) (Set.Icc 0 1) := by
  have hb : 0 < b := by
    obtain ⟨j0, hj0⟩ := hne
    exact ha.trans_le ((hlo j0 hj0).trans (hhi j0 hj0))
  have hder : ∀ s, HasDerivAt (fun t => diversity u (tilt p z t))
      (2 * cov (tilt p z s) z (meanDist u (tilt p z s))) s :=
    fun s => hasDerivAt_diversity hsymm fun i => hasDerivAt_tilt hp z s i
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) (fun s _ => (hder s).continuousAt.continuousWithinAt) ?_
  intro s hs
  rw [interior_Icc] at hs
  rw [(hder s).deriv]
  have hw := leader_weight_strict hp h1 hz hne hs.1
  have hthr' : b * (1 - tilt p z s k) < a * tilt p z s k := by
    have := hthr.trans_lt hw
    rw [div_lt_iff₀ (by linarith)] at this
    linarith
  have := cov_neg_of_far (v := meanDist u (tilt p z s)) (tilt_pos hp z s) (tilt_sum hp z s) hz hne fun j hj => by
    rw [← diversity_eq_mean]
    exact competitor_far hdiag hsymm hult ha hlo hhi (tilt_pos hp z s) (tilt_sum hp z s) hj hthr'
  linarith

/-- Exact change in one finite step. -/
theorem finite_change {u : ι → ι → ℝ} (hsymm : ∀ i j, u i j = u j i) (p q : ι → ℝ) :
    diversity u q - diversity u p = 2 * ∑ i, (q i - p i) * meanDist u p i + ∑ i, ∑ j, (q i - p i) * (q j - p j) * u i j := by
  have hs : ∑ i, ∑ j, (q i - p i) * p j * u i j = ∑ i, ∑ j, p i * (q j - p j) * u i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm j i]; ring
  have h1 : ∑ i, (q i - p i) * meanDist u p i = ∑ i, ∑ j, (q i - p i) * p j * u i j := by
    unfold meanDist
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : 2 * ∑ i, (q i - p i) * meanDist u p i
      = ∑ i, ∑ j, (q i - p i) * p j * u i j + ∑ i, ∑ j, p i * (q j - p j) * u i j := by rw [h1, two_mul]; rw [← hs]
  rw [h2]
  unfold diversity
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Theorem 11, third part: if weight does not move towards models that are farther from the rest, measured at the old
weights, diversity does not rise. -/
theorem no_rise_of_shift {d u : ι → ι → ℝ} (hu : IsScale d u) (hs : ∀ i j, d i j = d j i) (h1 : ∀ i j, u i j ≤ 1)
    {p q : ι → ℝ} (hpq : ∑ i, p i = ∑ i, q i) (h : ∑ i, (q i - p i) * meanDist u p i ≤ 0) : diversity u q ≤ diversity u p := by
  have e := finite_change (hu.symm hs) p q
  have hn := ultrametric_neg_type hu.nonneg h1 hu.diag (hu.symm hs) hu.ultra (x := fun i => q i - p i)
    (by rw [Finset.sum_sub_distrib, hpq, sub_self])
  linarith

end Landscapes
