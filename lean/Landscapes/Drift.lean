import Landscapes.Barriers

/-! Proposition 7 in full: the bar shrinks exactly when its death level rises no faster than its birth level, and the
rate at which each level moves, for a data law on a finite outcome space. -/

open Finset

namespace Landscapes

variable {Ω : Type*} [Fintype Ω]

/-- The converse of `lifetime_antitone`: along a shrinking bar, death rises no faster than birth. -/
theorem rates_of_antitone {b D : ℝ → ℝ} {s t : ℝ} (hb : Differentiable ℝ b) (hD : Differentiable ℝ D)
    (h : AntitoneOn (fun x => D x - b x) (Set.Icc s t)) : ∀ x ∈ Set.Ioo s t, deriv D x ≤ deriv b x := by
  intro x hx
  have hd : deriv (fun y => D y - b y) x = deriv D x - deriv b x := deriv_fun_sub (hD x) (hb x)
  have hw : derivWithin (fun y => D y - b y) (Set.Icc s t) x = deriv (fun y => D y - b y) x :=
    derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)
  have hn : derivWithin (fun y => D y - b y) (Set.Icc s t) x ≤ 0 := h.derivWithin_nonpos
  rw [hw, hd] at hn
  linarith

/-- Proposition 7 as an equivalence. -/
theorem lifetime_antitone_iff {b D : ℝ → ℝ} {s t : ℝ} (hb : Differentiable ℝ b) (hD : Differentiable ℝ D) :
    AntitoneOn (fun x => D x - b x) (Set.Icc s t) ↔ ∀ x ∈ Set.Ioo s t, deriv D x ≤ deriv b x :=
  ⟨rates_of_antitone hb hD, lifetime_antitone hb hD⟩

/-- The affinity `∑ √(p m)` moves at the rate `½ ∑ v √(m / p)` when the positive law `p` moves at velocity `v`. -/
theorem affinity_rate {p : ℝ → Ω → ℝ} {v m : Ω → ℝ} {t : ℝ} (hp : ∀ x, 0 < p t x) (hm : ∀ x, 0 ≤ m x)
    (hv : ∀ x, HasDerivAt (fun s => p s x) (v x) t) :
    HasDerivAt (fun s => ∑ x, √(p s x * m x)) (∑ x, v x * √(m x / p t x) / 2) t := by
  refine HasDerivAt.fun_sum fun x _ => ?_
  have h1 : HasDerivAt (fun s => √(p s x) * √(m x)) (v x / (2 * √(p t x)) * √(m x)) t :=
    ((hv x).sqrt (hp x).ne').mul_const _
  have e1 : (fun s => √(p s x * m x)) = fun s => √(p s x) * √(m x) := by
    funext s; exact Real.sqrt_mul' _ (hm x)
  have e2 : v x * √(m x / p t x) / 2 = v x / (2 * √(p t x)) * √(m x) := by
    rw [Real.sqrt_div (hm x)]
    rw [mul_div_assoc', div_div, div_mul_eq_mul_div, mul_comm √(p t x) 2]
  rw [e1, e2]; exact h1

/-- The Hellinger distance `d` from model `m` moves at the rate `-(∑ v √(m / p)) / (4 d)` while it is positive. -/
theorem distance_rate {p : ℝ → Ω → ℝ} {v m : Ω → ℝ} {t : ℝ} (hp : ∀ x, 0 < p t x) (hm : ∀ x, 0 ≤ m x)
    (hv : ∀ x, HasDerivAt (fun s => p s x) (v x) t) (hd : 0 < hell (p t) m) :
    HasDerivAt (fun s => hell (p s) m) (-(∑ x, v x * √(m x / p t x)) / (4 * hell (p t) m)) t := by
  have hd' : 0 < 1 - ∑ x, √(p t x * m x) := Real.sqrt_pos.mp hd
  have h := ((affinity_rate hp hm hv).const_sub 1).sqrt hd'.ne'
  have e : -(∑ x, v x * √(m x / p t x)) / (4 * √(1 - ∑ x, √(p t x * m x))) =
      -(∑ x, v x * √(m x / p t x) / 2) / (2 * √(1 - ∑ x, √(p t x * m x))) := by
    rw [← Finset.sum_div, ← neg_div, div_div]
    congr 1
    ring
  show HasDerivAt (fun s => √(1 - ∑ x, √(p s x * m x)))
    (-(∑ x, v x * √(m x / p t x)) / (4 * √(1 - ∑ x, √(p t x * m x)))) t
  rw [e]; exact h

/-- The rate of a bar that is born at model `m` and ends at model `k`. -/
theorem bar_rate {p : ℝ → Ω → ℝ} {v m k : Ω → ℝ} {t : ℝ} (hp : ∀ x, 0 < p t x) (hm : ∀ x, 0 ≤ m x) (hk : ∀ x, 0 ≤ k x)
    (hv : ∀ x, HasDerivAt (fun s => p s x) (v x) t) (hdm : 0 < hell (p t) m) (hdk : 0 < hell (p t) k) :
    HasDerivAt (fun s => hell (p s) k - hell (p s) m)
      ((∑ x, v x * √(m x / p t x)) / (4 * hell (p t) m) - (∑ x, v x * √(k x / p t x)) / (4 * hell (p t) k)) t := by
  have h := (distance_rate hp hk hv hdk).fun_sub (distance_rate hp hm hv hdm)
  have e : (∑ x, v x * √(m x / p t x)) / (4 * hell (p t) m) - (∑ x, v x * √(k x / p t x)) / (4 * hell (p t) k) =
      -(∑ x, v x * √(k x / p t x)) / (4 * hell (p t) k) - -(∑ x, v x * √(m x / p t x)) / (4 * hell (p t) m) := by
    rw [neg_div, neg_div]; ring
  rw [e]; exact h

end Landscapes
