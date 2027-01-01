import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Horizon and entropic force

Node of the theory: `Unification.GeometricStatisticalCorrespondence`.
-/

namespace AbstractPhysics.Unification.GeometricStatisticalCorrespondence

section

open Matrix Finset

/-- CL-T010. The entropic-force route: with `T = 2Mc²/(N k_B)`, `N = 4π r² c³/(G ħ)` and
`dS/dx = 2π k_B m c/ħ`, the force `T dS/dx` is `G M m/r²`. -/
theorem verlinde_force (G M m r c ħ kB : ℝ) (hG : G ≠ 0) (hr : r ≠ 0) (hc : c ≠ 0)
    (hħ : ħ ≠ 0) (hk : kB ≠ 0) :
    (2 * M * c ^ 2 / ((4 * Real.pi * r ^ 2 * c ^ 3 / (G * ħ)) * kB))
        * (2 * Real.pi * kB * m * c / ħ) = G * M * m / r ^ 2 := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- CL-T010. The horizon route: the coupling `2π/η` with `η = 1/(4G)` is `8πG`. -/
theorem horizon_coupling (G : ℝ) (hG : G ≠ 0) : 2 * Real.pi / (1 / (4 * G)) = 8 * Real.pi * G := by
  field_simp; ring

/-- CL-T014. The weight of a segment of a pencil: `∫_{−l}^{0} λ dλ = −l²/2`. -/
theorem segment_weight (l : ℝ) : ∫ x in (-l)..0, x = -(l ^ 2 / 2) := by
  rw [integral_id]; ring

/-- CL-T014. The relation of Clausius on a horizon segment, to leading order. With constant
values `Ric`, `T` on a segment of length `l` of a pencil, heat `δQ = −a ∫ λ T dλ`, entropy
change `δS = −η ∫ λ Ric dλ` and temperature `a/(2π)`: if `δQ = (a/(2π)) δS` with `a ≠ 0`,
`l ≠ 0`, `η ≠ 0`, then `Ric = (2π/η) T`. The scale `a` of the boost and the length cancel. -/
theorem clausius_null_law (a l η Ric T : ℝ) (ha : a ≠ 0) (hl : l ≠ 0) (hη : η ≠ 0)
    (h : -a * ∫ x in (-l)..0, x * T = a / (2 * Real.pi) * (-η * ∫ x in (-l)..0, x * Ric)) :
    Ric = 2 * Real.pi / η * T := by
  have hT : ∫ x in (-l)..0, x * T = -(l ^ 2 / 2) * T := by
    rw [intervalIntegral.integral_mul_const, segment_weight]
  have hR : ∫ x in (-l)..0, x * Ric = -(l ^ 2 / 2) * Ric := by
    rw [intervalIntegral.integral_mul_const, segment_weight]
  rw [hT, hR] at h
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  field_simp at h ⊢
  linarith

end

end AbstractPhysics.Unification.GeometricStatisticalCorrespondence
