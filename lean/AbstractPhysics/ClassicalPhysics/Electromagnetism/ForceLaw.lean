import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-!
# Force law

Node of the theory: `ClassicalPhysics.Electromagnetism`.
-/

namespace AbstractPhysics.ClassicalPhysics.Electromagnetism

section

open Matrix

variable {R : Type*} [CommRing R]

/-- The curl of a vector field from its gradient values `G i j = ∂_i A_j`. -/
def curlOfGradient (G : Fin 3 → Fin 3 → R) : Fin 3 → R :=
  ![G 1 2 - G 2 1, G 2 0 - G 0 2, G 0 1 - G 1 0]

/-- `ṙ_j (∂_iA_j − ∂_jA_i) = (ṙ × (∇×A))_i`. -/
theorem rate_cross_curl (G : Fin 3 → Fin 3 → R) (v : Fin 3 → R) (i : Fin 3) :
    ∑ j, v j * (G i j - G j i) = (v ⨯₃ curlOfGradient G) i := by
  fin_cases i <;> simp [curlOfGradient, cross_apply, Fin.sum_univ_three] <;> ring

/-- **EM (59):** the Euler–Lagrange expression of `L_int`. -/
theorem lagrange_expression (q : R) (G : Fin 3 → Fin 3 → R) (v dA gΦ : Fin 3 → R) (i : Fin 3) :
    q * (∑ j, v j * G i j - gΦ i) - q * (dA i + ∑ j, v j * G j i)
      = q * (-gΦ i - dA i + ∑ j, v j * (G i j - G j i)) := by
  simp [Fin.sum_univ_three]; ring

/-- **EM (60):** `F = q (E + ṙ × B)` with `E = −∇Φ − ∂ₜA_s`, `B = ∇ × A_s`. -/
theorem lorentz_form (q : R) (G : Fin 3 → Fin 3 → R) (v dA gΦ : Fin 3 → R) (i : Fin 3) :
    q * (∑ j, v j * G i j - gΦ i) - q * (dA i + ∑ j, v j * G j i)
      = q * ((-gΦ - dA) i + (v ⨯₃ curlOfGradient G) i) := by
  rw [lagrange_expression, rate_cross_curl]; simp

end

end AbstractPhysics.ClassicalPhysics.Electromagnetism
