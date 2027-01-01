import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Algebra.Basic

/-!
# Energy differential

Node of the theory: `ClassicalPhysics.Thermodynamics`.
-/

namespace AbstractPhysics.ClassicalPhysics.Thermodynamics

section

open Finset

variable {ι : Type*}

theorem energy_differential_split (s : Finset ι) (p E p' E' : ι → ℝ → ℝ) (t : ℝ)
    (hp : ∀ i ∈ s, HasDerivAt (p i) (p' i t) t) (hE : ∀ i ∈ s, HasDerivAt (E i) (E' i t) t) :
    HasDerivAt (fun x => ∑ i ∈ s, p i x * E i x)
      (∑ i ∈ s, p i t * E' i t + ∑ i ∈ s, E i t * p' i t) t := by
  have h : HasDerivAt (fun x => ∑ i ∈ s, p i x * E i x)
      (∑ i ∈ s, (p' i t * E i t + p i t * E' i t)) t :=
    HasDerivAt.fun_sum (fun i hi => (hp i hi).mul (hE i hi))
  convert h using 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

theorem heat_term_is_T_dS (s : Finset ι) (lnp E dp : ι → ℝ) (β lnZ : ℝ)
    (hG : ∀ i ∈ s, lnp i = -β * E i - lnZ) (hsum : ∑ i ∈ s, dp i = 0) :
    -∑ i ∈ s, (lnp i + 1) * dp i = β * ∑ i ∈ s, E i * dp i := by
  have h1 : ∑ i ∈ s, (lnp i + 1) * dp i = ∑ i ∈ s, (-β * (E i * dp i) + (1 - lnZ) * dp i) := by
    apply Finset.sum_congr rfl
    intro i hi; rw [hG i hi]; ring
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  ring

end

end AbstractPhysics.ClassicalPhysics.Thermodynamics
