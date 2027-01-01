import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic
import AbstractPhysics.AbstractStructure.Statistics.Covariance

/-!
# Means of products

Node of the theory: `AbstractStructure.Statistics`.
-/

namespace AbstractPhysics.AbstractStructure.Statistics.State

open AbstractPhysics.AbstractStructure.Statistics

section

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (s : State A)

/-- EM-T001. The mean of a product is the product of the means plus the mean of the product
of the centred elements: the correlation that a description in means alone loses. -/
theorem mean_of_product (X Y : A) :
    s.φ (X * Y) = s.φ X * s.φ Y + s.φ (s.centre X * s.centre Y) := by
  simp only [centre_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    map_sub, map_smul, smul_eq_mul, s.map_one]
  ring

/-- QU-T010. Factorization gives zero covariance: if `φ(X* Y) = conj(φ X) φ(Y)`, then
`Γ(X, Y) = 0`. This is the case for elements of two parts of a composite in a product state. -/
theorem cov_of_factorizing (X Y : A) (h : s.φ (star X * Y) = (starRingEnd ℂ) (s.φ X) * s.φ Y) :
    s.cov X Y = 0 := by
  rw [cov_eq, h, sub_self]

/-- EM-T001. A component of the mean of a cross product:
`φ(u₂B₃ − u₃B₂) = (φu₂ φB₃ − φu₃ φB₂) + φ(δu₂ δB₃ − δu₃ δB₂)`. -/
theorem mean_of_cross (u₂ u₃ B₂ B₃ : A) :
    s.φ (u₂ * B₃ - u₃ * B₂) = (s.φ u₂ * s.φ B₃ - s.φ u₃ * s.φ B₂)
      + s.φ (s.centre u₂ * s.centre B₃ - s.centre u₃ * s.centre B₂) := by
  rw [map_sub, s.mean_of_product u₂ B₃, s.mean_of_product u₃ B₂, map_sub]; ring

end

end AbstractPhysics.AbstractStructure.Statistics.State
