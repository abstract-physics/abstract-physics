import AbstractPhysics.AbstractStructure.Statistics.Covariance
import AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Statistical generation

Node of the theory: `AbstractStructure.Statistics`.
-/

namespace AbstractPhysics.AbstractStructure.Statistics.State

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate PowerSeries

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

variable (s : State A)

/-- The formal series of `φ(Y e^{tX})`: `Σ φ(Y Xⁿ) tⁿ/n!`. -/
noncomputable def tilt (X Y : A) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => s.φ (Y * X ^ n) / (n.factorial : ℂ)

/-- The generating series of the moments, `M(t) = Σ φ(Xⁿ) tⁿ/n!`. -/
noncomputable def mgf (X : A) : ℂ⟦X⟧ := s.tilt X 1

@[simp] theorem coeff_tilt (X Y : A) (n : ℕ) :
    coeff n (s.tilt X Y) = s.φ (Y * X ^ n) / (n.factorial : ℂ) := by
  simp [tilt]

theorem constantCoeff_tilt (X Y : A) : constantCoeff (s.tilt X Y) = s.φ Y := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_tilt]; simp

theorem constantCoeff_mgf (X : A) : constantCoeff (s.mgf X) = 1 := by
  rw [mgf, constantCoeff_tilt, s.map_one]

/-- `d/dt φ(Y e^{tX}) = φ(Y X e^{tX})`. -/
theorem derivative_tilt (X Y : A) :
    PowerSeries.derivative (s.tilt X Y) = s.tilt X (Y * X) := by
  ext n
  rw [coeff_derivative, coeff_tilt, coeff_tilt, pow_succ', mul_assoc, Nat.factorial_succ]
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h' : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  push_cast
  field_simp

/-- M4-T020. Statistical generation. With `M = φ(e^{tX})` and `B = M'/M = φ(X e^{tX})/M`:
`B' + B² = φ(X² e^{tX})/M`. -/
theorem statistical_generation (X : A) :
    PowerSeries.derivative (s.tilt X X * (s.mgf X)⁻¹)
        + (s.tilt X X * (s.mgf X)⁻¹) * (s.tilt X X * (s.mgf X)⁻¹)
      = s.tilt X (X * X) * (s.mgf X)⁻¹ := by
  have hM : constantCoeff (s.mgf X) ≠ 0 := by rw [constantCoeff_mgf]; exact one_ne_zero
  have h1 : s.mgf X * (s.mgf X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hM
  have h2 : (s.mgf X)⁻¹ * s.mgf X = 1 := by rw [mul_comm, h1]
  let D : ℂ⟦X⟧ →+ ℂ⟦X⟧ :=
    AddMonoidHom.mk' (fun f => PowerSeries.derivative f) (fun a b => map_add _ a b)
  have hD : ∀ a b : ℂ⟦X⟧, D (a * b) = D a * b + a * D b := by
    intro a b
    simp only [D, AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul]
    ring
  have h := log_derivative D hD (s.mgf X) (s.mgf X)⁻¹ h1 h2
  simp only [D, AddMonoidHom.mk'_apply] at h
  have e1 : PowerSeries.derivative (s.mgf X) = s.tilt X X := by
    rw [mgf, derivative_tilt, one_mul]
  rw [e1, derivative_tilt] at h
  exact h

/-- M4-T020. At zero parameter: `B(0) = φ(X)` and `B'(0) = φ(X²) − φ(X)²`. -/
theorem statistical_generation_zero (X : A) :
    constantCoeff (s.tilt X X * (s.mgf X)⁻¹) = s.φ X ∧
    constantCoeff (PowerSeries.derivative (s.tilt X X * (s.mgf X)⁻¹))
      = s.φ (X * X) - s.φ X * s.φ X := by
  have hi : constantCoeff ((s.mgf X)⁻¹) = 1 := by
    rw [PowerSeries.constantCoeff_inv, constantCoeff_mgf, inv_one]
  have hB : constantCoeff (s.tilt X X * (s.mgf X)⁻¹) = s.φ X := by
    rw [map_mul, hi, constantCoeff_tilt, mul_one]
  refine ⟨hB, ?_⟩
  have h := congrArg constantCoeff (s.statistical_generation X)
  simp only [map_add, map_mul, hi, constantCoeff_tilt, mul_one] at h
  linear_combination h

/-- M4-T020. For self-adjoint `X` the derivative of `B` at zero is the covariance. -/
theorem statistical_generation_cov (X : A) (hX : star X = X) :
    constantCoeff (PowerSeries.derivative (s.tilt X X * (s.mgf X)⁻¹)) = s.cov X X := by
  rw [(s.statistical_generation_zero X).2, cov_eq, hX]
  have : conj (s.φ X) = s.φ X := by rw [← s.map_star, hX]
  rw [this]

end

end AbstractPhysics.AbstractStructure.Statistics.State
