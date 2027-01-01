import AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration

/-!
# Linearized flow

Node of the theory: `AbstractStructure.Dynamics`.
-/

namespace AbstractPhysics.AbstractStructure.Dynamics

open AbstractPhysics.AbstractStructure.CoreForms

section

variable {A : Type*} [Ring A]

/-- M4-T021. Matrix Riccati equation of a transported frame. -/
theorem matrix_riccati (D : A →+ A) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (Q Qi P a b c a' : A) (h1 : Q * Qi = 1) (h2 : Qi * Q = 1)
    (hQ : D Q = a * Q + b * P) (hP : D P = c * Q - a' * P) :
    D (P * Qi) = c - a' * (P * Qi) - (P * Qi) * a - (P * Qi) * b * (P * Qi) := by
  rw [hD, deriv_inverse D hD Q Qi h1 h2, hP, hQ]
  have e1 : (c * Q - a' * P) * Qi = c - a' * (P * Qi) := by
    rw [sub_mul, mul_assoc, h1, mul_one, mul_assoc]
  have e2 : P * -(Qi * (a * Q + b * P) * Qi) = -(P * Qi * a) - P * Qi * b * (P * Qi) := by
    have : Qi * (a * Q + b * P) * Qi = Qi * a * (Q * Qi) + Qi * b * (P * Qi) := by noncomm_ring
    rw [this, h1]; noncomm_ring
  rw [e1, e2]; abel

/-- M4-T021. The mechanical case: `Q' = μP`, `P' = cQ`, `μ` a constant of the derivation.
Then `B = μ P Q⁻¹` satisfies `B' + B² = μ c`. For `H = p²/(2m) + V`: `μ = 1/m`,
`c = −Hess V`. -/
theorem matrix_riccati_mechanical (D : A →+ A) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (Q Qi P c μ : A) (h1 : Q * Qi = 1) (h2 : Qi * Q = 1) (hμ : D μ = 0)
    (hQ : D Q = μ * P) (hP : D P = c * Q) :
    D (μ * (P * Qi)) + (μ * (P * Qi)) * (μ * (P * Qi)) = μ * c := by
  have h := matrix_riccati D hD Q Qi P 0 μ c 0 h1 h2 (by rw [hQ]; simp) (by rw [hP]; simp)
  rw [hD, hμ, h]
  generalize P * Qi = L
  noncomm_ring

end

end AbstractPhysics.AbstractStructure.Dynamics
