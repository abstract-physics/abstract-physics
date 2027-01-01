import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Part
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic
import AbstractPhysics.AbstractStructure.Statistics.Concentration
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Linear evolution

Node of the theory: `AbstractStructure.Dynamics`.
-/

namespace AbstractPhysics.AbstractStructure.Dynamics

open AbstractPhysics.AbstractStructure.Statistics

section

set_option linter.style.longLine false

open Polynomial

open PowerSeries

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- M2-X004. The rows of evolution (the quantum history with `c = −iE`, the thermal family with
`c = −E`): the history `ψ = exp(c t)` satisfies `ψ' = c ψ`. -/
theorem evolution_solution (c : F) :
    PowerSeries.derivative (rescale c (exp F)) = c • rescale c (exp F) := by
  rw [derivative_rescale, derivative_exp]

/-- M2-X004. The constant history `1` does not satisfy it when `c ≠ 0`. -/
theorem evolution_nonsolution (c : F) (hc : c ≠ 0) :
    PowerSeries.derivative (1 : F⟦X⟧) ≠ c • (1 : F⟦X⟧) := by
  intro h
  have h0 := congrArg (coeff 0) h
  simp at h0
  exact hc h0.symm

end

end AbstractPhysics.AbstractStructure.Dynamics
