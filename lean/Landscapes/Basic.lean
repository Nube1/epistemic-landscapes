import Mathlib

/-! Finite dictionaries: weighted means, component diversity and Hellinger distance. -/

open Finset

namespace Landscapes

variable {ι : Type*} [Fintype ι]

/-- Mean of `v` under the weights `p`. -/
def mean (p v : ι → ℝ) : ℝ := ∑ i, p i * v i

/-- `∑ᵢⱼ pᵢ pⱼ uᵢⱼ`: component diversity when `u` is the scale at which models connect,
mean pairwise distance when `u` is the distance itself. -/
def diversity (u : ι → ι → ℝ) (p : ι → ℝ) : ℝ := ∑ i, ∑ j, p i * p j * u i j

/-- Mean distance of model `i` from a random draw. -/
def meanDist (u : ι → ι → ℝ) (p : ι → ℝ) (i : ι) : ℝ := ∑ j, p j * u i j

/-- Covariance of `z` and `v` under `p`. -/
def cov (p z v : ι → ℝ) : ℝ := ∑ i, p i * (z i - mean p z) * v i

/-- A probability law on a finite set. -/
structure IsLaw (p : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  sum_one : ∑ i, p i = 1

/-- Hellinger affinity and squared distance. -/
noncomputable def affinity (p q : ι → ℝ) : ℝ := ∑ i, √(p i * q i)
noncomputable def hellSq (p q : ι → ℝ) : ℝ := 1 - affinity p q
noncomputable def hell (p q : ι → ℝ) : ℝ := √(hellSq p q)

theorem diversity_eq_mean (u : ι → ι → ℝ) (p : ι → ℝ) :
    diversity u p = mean p (meanDist u p) := by
  unfold diversity mean meanDist
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem cov_eq (p z v : ι → ℝ) : cov p z v = mean p (fun i => z i * v i) - mean p z * mean p v := by
  unfold cov
  have : ∀ i, p i * (z i - mean p z) * v i = p i * (z i * v i) - mean p z * (p i * v i) := fun i => by ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rfl

end Landscapes
