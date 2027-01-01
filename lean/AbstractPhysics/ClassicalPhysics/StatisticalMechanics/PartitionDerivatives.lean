import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Algebra.Basic

/-!
# Partition derivatives

Node of the theory: `ClassicalPhysics.StatisticalMechanics`.
-/

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset

variable {ι : Type*}

theorem partition_deriv (s : Finset ι) (E : ι → ℝ) (β : ℝ) :
    HasDerivAt (fun b => ∑ i ∈ s, Real.exp (-b * E i)) (-∑ i ∈ s, E i * Real.exp (-β * E i)) β := by
  have h : HasDerivAt (fun b => ∑ i ∈ s, Real.exp (-b * E i))
      (∑ i ∈ s, Real.exp (-β * E i) * (-E i)) β := by
    apply HasDerivAt.fun_sum
    intro i _
    have h1 : HasDerivAt (fun b : ℝ => -b * E i) (-E i) β := by
      have := ((hasDerivAt_id β).neg).mul_const (E i)
      simpa using this
    exact h1.exp
  convert h using 1
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _; ring

/-- `(ln Z)' = Z'/Z = −U` with `U = Σ Eᵢ e^{−βEᵢ}/Z`. -/
theorem mean_energy_from_log_partition (s : Finset ι) (E : ι → ℝ) (β : ℝ)
    (hZ : 0 < ∑ i ∈ s, Real.exp (-β * E i)) :
    HasDerivAt (fun b => Real.log (∑ i ∈ s, Real.exp (-b * E i)))
      (-((∑ i ∈ s, E i * Real.exp (-β * E i)) / ∑ i ∈ s, Real.exp (-β * E i))) β := by
  have := (partition_deriv s E β).log hZ.ne'
  convert this using 1
  ring

/-- With `A = Σ Eᵢ e^{−βEᵢ}`, `B = Σ Eᵢ² e^{−βEᵢ}`, `A' = −B`, `Z' = −A`: `(A/Z)' = −(B/Z − (A/Z)²)`. -/
theorem variance_from_mean_energy (A Z : ℝ → ℝ) (a z b β : ℝ) (hA : HasDerivAt A (-b) β)
    (hZd : HasDerivAt Z (-a) β) (ha : A β = a) (hz : Z β = z) (hz0 : z ≠ 0) :
    HasDerivAt (fun x => A x / Z x) (-(b / z - (a / z) ^ 2)) β := by
  have h := hA.div hZd (by rw [hz]; exact hz0)
  convert h using 1
  rw [ha, hz]
  field_simp
  ring

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics
