import Mathlib.Tactic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Data.Real.Basic

/-!
# Force on moment

Node of the theory: `ClassicalPhysics.Electromagnetism`.
-/

namespace AbstractPhysics.ClassicalPhysics.Electromagnetism

section

open Matrix

/-- **The torque on a moment:** `(δθ × m)·B = δθ·(m × B)`. -/
theorem turning_work (δθ m B : Fin 3 → ℝ) : (δθ ⨯₃ m) ⬝ᵥ B = δθ ⬝ᵥ (m ⨯₃ B) := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- The curl from the matrix of derivatives `J i j = ∂_j B_i`. -/
def curlOf (J : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![J 2 1 - J 1 2, J 0 2 - J 2 0, J 1 0 - J 0 1]

/-- **The force on a moment:** `∇(m·B) = (m·∇)B + m × (∇×B)`, component `j`. -/
theorem force_identity (m : Fin 3 → ℝ) (J : Fin 3 → Fin 3 → ℝ) (j : Fin 3) :
    ∑ i, m i * J i j = (∑ i, m i * J j i) + (m ⨯₃ curlOf J) j := by
  fin_cases j <;> simp [cross_apply, curlOf, Fin.sum_univ_three] <;> ring

/-- Where the curl of the field vanishes the force is `(m·∇)B`. -/
theorem force_curl_free (m : Fin 3 → ℝ) (J : Fin 3 → Fin 3 → ℝ) (h : curlOf J = 0) (j : Fin 3) :
    ∑ i, m i * J i j = ∑ i, m i * J j i := by
  rw [force_identity, h]; fin_cases j <;> simp [cross_apply]

/-- The field of a moment at the origin, up to the constant: `[3 n (n·m₁) − m₁]/r³`. -/
noncomputable def momentField (m₁ n : Fin 3 → ℝ) (r : ℝ) : Fin 3 → ℝ :=
  (1 / r ^ 3) • ((3 * (n ⬝ᵥ m₁)) • n - m₁)

/-- **Two moments:** the interaction energy `−m₂·B₁` is symmetric in the two moments. -/
theorem two_moments_symmetric (m₁ m₂ n : Fin 3 → ℝ) (r : ℝ) :
    m₂ ⬝ᵥ momentField m₁ n r = m₁ ⬝ᵥ momentField m₂ n r := by
  simp only [momentField, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  rw [dotProduct_comm m₂ n, dotProduct_comm m₁ n, dotProduct_comm m₂ m₁]; ring

/-- The interaction energy in closed form: `m₂·B₁ = [3 (n·m₁)(n·m₂) − m₁·m₂]/r³`. -/
theorem two_moments_energy (m₁ m₂ n : Fin 3 → ℝ) (r : ℝ) :
    m₂ ⬝ᵥ momentField m₁ n r = (3 * (n ⬝ᵥ m₁) * (n ⬝ᵥ m₂) - m₁ ⬝ᵥ m₂) / r ^ 3 := by
  simp only [momentField, dotProduct_smul, dotProduct_sub, smul_eq_mul]
  rw [dotProduct_comm m₂ n, dotProduct_comm m₂ m₁]; ring

end

end AbstractPhysics.ClassicalPhysics.Electromagnetism
