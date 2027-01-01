import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Kinetic variation

Node of the theory: `ClassicalPhysics.Mechanics`.
-/

namespace AbstractPhysics.ClassicalPhysics.Mechanics

section

open Finset

variable {ι : Type*}

/-- Integration by parts with a variation that vanishes at both endpoints. -/
theorem first_variation_kinetic (a b : ℝ) (v v' η η' : ℝ → ℝ)
    (hv : ∀ x ∈ Set.uIcc a b, HasDerivAt v (v' x) x) (hη : ∀ x ∈ Set.uIcc a b, HasDerivAt η (η' x) x)
    (hv' : IntervalIntegrable v' MeasureTheory.volume a b)
    (hη' : IntervalIntegrable η' MeasureTheory.volume a b) (ha : η a = 0) (hb : η b = 0) :
    ∫ x in a..b, v x * η' x = -∫ x in a..b, v' x * η x := by
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hv hη hv' hη'
  rw [h, ha, hb]; ring

end

end AbstractPhysics.ClassicalPhysics.Mechanics
