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
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# Newton and hamilton histories

Node of the theory: `ClassicalPhysics.Mechanics`.
-/

namespace AbstractPhysics.ClassicalPhysics.Mechanics

section

set_option linter.style.longLine false

open Polynomial

/-- The two actions of the Newtonian row on a polynomial history `q`: `m q̈` and the force. -/
noncomputable def newtonA (m : ℚ) (q : ℚ[X]) : ℚ[X] := C m * derivative (derivative q)

/-- A constant force. -/
noncomputable def newtonB (f : ℚ) (_q : ℚ[X]) : ℚ[X] := C f

/-- M2-X004. The history `q = f t²/(2m)` satisfies the Newtonian row. -/
theorem newton_solution (m f : ℚ) (hm : m ≠ 0) :
    newtonA m (C (f / (2 * m)) * X ^ 2) = newtonB f (C (f / (2 * m)) * X ^ 2) := by
  unfold newtonA newtonB
  have e : derivative (derivative (C (f / (2 * m)) * (X : ℚ[X]) ^ 2)) = C (f / m) := by
    simp only [derivative_mul, derivative_C, zero_mul, zero_add, derivative_X_pow, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, derivative_X, mul_one, map_ofNat]
    have h2 : (2 : ℚ[X]) = C 2 := (map_ofNat C 2).symm
    rw [h2, derivative_C, zero_mul, zero_add, ← C_mul]
    congr 1; field_simp
  rw [e, ← C_mul]; congr 1; field_simp

/-- M2-X004. The history at rest does not satisfy it when the force is not zero. -/
theorem newton_nonsolution (m f : ℚ) (hf : f ≠ 0) : newtonA m 0 ≠ newtonB f 0 := by
  unfold newtonA newtonB
  simp only [derivative_zero, mul_zero]
  intro h
  rw [← C_0] at h
  exact hf (C_inj.1 h).symm

/-- The two actions of the Hamiltonian row on a history `(q, p)`, for `H = p²/(2m) − f q`. -/
noncomputable def hamA (z : ℚ[X] × ℚ[X]) : ℚ[X] × ℚ[X] := (derivative z.1, derivative z.2)

noncomputable def hamB (m f : ℚ) (z : ℚ[X] × ℚ[X]) : ℚ[X] × ℚ[X] := (C (1 / m) * z.2, C f)

/-- M2-X004. The Hamiltonian row holds for `(q, p)` iff `p = m q̇` and the Newtonian row holds
for `q`. -/
theorem hamilton_iff_newton (m f : ℚ) (hm : m ≠ 0) (z : ℚ[X] × ℚ[X]) :
    hamA z = hamB m f z ↔ z.2 = C m * derivative z.1 ∧ newtonA m z.1 = newtonB f z.1 := by
  unfold hamA hamB newtonA newtonB
  rw [Prod.ext_iff]
  have hC : (C m : ℚ[X]) * C (1 / m) = 1 := by rw [← C_mul]; simp [hm]
  constructor
  · rintro ⟨h1, h2⟩
    simp only at h1 h2
    have hp : z.2 = C m * derivative z.1 := by
      rw [h1, ← mul_assoc, hC, one_mul]
    refine ⟨hp, ?_⟩
    rw [← h2, hp, derivative_mul, derivative_C, zero_mul, zero_add]
  · rintro ⟨hp, hN⟩
    refine ⟨?_, ?_⟩
    · simp only
      rw [hp, ← mul_assoc, mul_comm (C (1 / m)), hC, one_mul]
    · simp only
      rw [hp, derivative_mul, derivative_C, zero_mul, zero_add]
      exact hN

end

end AbstractPhysics.ClassicalPhysics.Mechanics
