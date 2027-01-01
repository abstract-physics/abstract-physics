import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic

/-!
# Generator combinations

Node of the theory: `ClassicalPhysics.Electromagnetism`.
-/

namespace AbstractPhysics.ClassicalPhysics.Electromagnetism

section

open Matrix

variable {R : Type*} [CommRing R]

/-- EM (9): the generator-rate combination `X = ∂ₜ a + ∇ψ`. -/
def genX (s : R) (k a : Fin 3 → R) (ψ : R) : Fin 3 → R := s • a + ψ • k

/-- EM (9): the rotational derivative `Y = ∇ × a`. -/
def genY (k a : Fin 3 → R) : Fin 3 → R := k ⨯₃ a

/-- EM (9): `E = −γ X`. -/
def fieldE (γ s : R) (k a : Fin 3 → R) (ψ : R) : Fin 3 → R := -(γ • genX s k a ψ)

/-- EM (9): `B = γ Y`. -/
def fieldB (γ : R) (k a : Fin 3 → R) : Fin 3 → R := γ • genY k a

/-- EM (9), second form: `E = −∇Φ − ∂ₜ A_s` with `Φ = γ ψ`, `A_s = γ a`. -/
theorem fieldE_potentials (γ s : R) (k a : Fin 3 → R) (ψ : R) :
    fieldE γ s k a ψ = -((γ * ψ) • k) - s • (γ • a) := by
  ext i; simp [fieldE, genX]; ring

/-- EM (9), second form: `B = ∇ × A_s` with `A_s = γ a`. -/
theorem fieldB_potentials (γ : R) (k a : Fin 3 → R) : fieldB γ k a = k ⨯₃ (γ • a) := by
  ext i; fin_cases i <;> simp [fieldB, genY, cross_apply] <;> ring

/-- `X` is linear in `(a, ψ)`: used for the variation EM (36), (39). -/
theorem genX_linear (s ε : R) (k a δa : Fin 3 → R) (ψ δψ : R) :
    genX s k (a + ε • δa) (ψ + ε * δψ) = genX s k a ψ + ε • genX s k δa δψ := by
  ext i; simp [genX]; ring

/-- `Y` is linear in `a`: used for the variation EM (36), (39). -/
theorem genY_linear (ε : R) (k a δa : Fin 3 → R) :
    genY k (a + ε • δa) = genY k a + ε • genY k δa := by
  ext i; fin_cases i <;> simp [genY, cross_apply] <;> ring

/-- **EM (17):** `∇ · B = 0`. -/
theorem div_fieldB (γ : R) (k a : Fin 3 → R) : k ⬝ᵥ fieldB γ k a = 0 := by
  simp [fieldB, genY, cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- **EM (27):** `∇ × E = −∂ₜ B`. -/
theorem curl_fieldE (γ s : R) (k a : Fin 3 → R) (ψ : R) :
    k ⨯₃ fieldE γ s k a ψ = -(s • fieldB γ k a) := by
  ext i; fin_cases i <;> simp [fieldE, fieldB, genX, genY, cross_apply] <;> ring

/-- **EM (25)–(26):** `X` is unchanged by `a ↦ a + ∇ζ`, `ψ ↦ ψ − ∂ₜ ζ`. -/
theorem genX_representation (s : R) (k a : Fin 3 → R) (ψ ζ : R) :
    genX s k (a + ζ • k) (ψ - s * ζ) = genX s k a ψ := by
  ext i; simp [genX]; ring

/-- **EM (25)–(26):** `Y` is unchanged by `a ↦ a + ∇ζ`. -/
theorem genY_representation (k a : Fin 3 → R) (ζ : R) : genY k (a + ζ • k) = genY k a := by
  ext i; fin_cases i <;> simp [genY, cross_apply] <;> ring

/-- EM (25) in the potentials: `A_s ↦ A_s + ∇χ`, `Φ ↦ Φ − ∂ₜ χ` with `χ = γ ζ` leaves `E`
and `B` unchanged. -/
theorem fields_representation (γ s : R) (k a : Fin 3 → R) (ψ ζ : R) :
    fieldE γ s k (a + ζ • k) (ψ - s * ζ) = fieldE γ s k a ψ
      ∧ fieldB γ k (a + ζ • k) = fieldB γ k a := by
  simp only [fieldE, fieldB, genX_representation, genY_representation, and_self]

/-- EM §5: in a combination `a₁ ∇Φ + a₂ ∂ₜ A_s`, invariance under `A_s ↦ A_s + ∇χ`,
`Φ ↦ Φ − ∂ₜ χ` for every `χ` forces `a₁ = a₂` (shown here on a mode with a non-zero
component of `s k`). -/
theorem invariant_combination (a₁ a₂ s : R) (k : Fin 3 → R) (i : Fin 3)
    (h : ∀ χ : R, a₁ * (-(s * χ)) * k i + a₂ * s * (χ * k i) = 0)
    (hreg : ∀ x : R, s * k i * x = 0 → x = 0) : a₁ = a₂ := by
  have h1 := h 1
  have : s * k i * (a₂ - a₁) = 0 := by linear_combination h1
  have := hreg _ this
  exact (sub_eq_zero.mp this).symm

end

end AbstractPhysics.ClassicalPhysics.Electromagnetism
