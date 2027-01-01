import AbstractPhysics.ClassicalPhysics.Electromagnetism.GeneratorVariation
import AbstractPhysics.ClassicalPhysics.Electromagnetism.GeneratorCombinations

/-!
# Field equations

Node of the theory: `ClassicalPhysics.Electromagnetism`.
-/

namespace AbstractPhysics.ClassicalPhysics.Electromagnetism

section

open Matrix

variable {K : Type*} [Field K]

/-- EM (10): the electric response `ε_s = ρ_s/γ²`. -/
def epsS (ρs γ : K) : K := ρs / γ ^ 2

/-- EM (10): the magnetic response `κ = γ²/H`. -/
def kappa (γ H : K) : K := γ ^ 2 / H

/-- EM (10) with `γ = b_s/2`: `ε_s = 4ρ_s/b_s²`, `κ = b_s²/(4H)`. -/
theorem responses_in_bs (ρs H bs : K) (h2 : (2 : K) ≠ 0) (hb : bs ≠ 0) (hH : H ≠ 0) :
    epsS ρs (bs / 2) = 4 * ρs / bs ^ 2 ∧ kappa (bs / 2) H = bs ^ 2 / (4 * H) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  constructor
  · simp only [epsS]; field_simp; ring
  · simp only [kappa]; field_simp; ring

/-- `ε_s κ = ρ_s/H` (EM (66): `c_EM² = 1/(ε_s κ) = H/ρ_s`). -/
theorem epsS_mul_kappa (ρs γ H : K) (hγ : γ ≠ 0) : epsS ρs γ * kappa γ H = ρs / H := by
  simp only [epsS, kappa]; field_simp

/-- **EM (38):** `∇·E = ρ/ε_s`. -/
theorem first_field_equation (ρs γ s : K) (k a : Fin 3 → K) (ψ ρ : K) (hγ : γ ≠ 0) (hρ : ρs ≠ 0)
    (h : scalarCoefficient ρs γ s k a ψ ρ = 0) :
    k ⬝ᵥ fieldE γ s k a ψ = ρ / epsS ρs γ := by
  have hE : k ⬝ᵥ fieldE γ s k a ψ = -(γ * (k ⬝ᵥ genX s k a ψ)) := by
    simp [fieldE, dotProduct, Fin.sum_univ_three]; ring
  have hX : k ⬝ᵥ genX s k a ψ = -(γ * ρ) / ρs := by
    field_simp
    simp only [scalarCoefficient] at h
    linear_combination -h
  rw [hE, hX]; simp only [epsS]; field_simp

/-- **EM (43):** `∇×B = κ (C + ∇×M) + ε_s κ ∂ₜE`, the coefficient `ε_s κ` written as
`ρ_s/H` (see `epsS_mul_kappa`). -/
theorem fourth_field_equation_reduced (ρs H γ s : K) (k a : Fin 3 → K) (ψ : K) (C M : Fin 3 → K) (hH : H ≠ 0)
    (h : vectorCoefficient ρs H γ s k a ψ C M = 0) :
    k ⨯₃ fieldB γ k a
      = kappa γ H • (C + k ⨯₃ M) + (ρs / H * s) • fieldE γ s k a ψ := by
  have hk : k ⨯₃ fieldB γ k a = γ • (k ⨯₃ genY k a) := by
    ext i; fin_cases i <;> simp [fieldB, cross_apply]
  ext i
  have hi := congrFun h i
  simp only [vectorCoefficient, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul, Pi.zero_apply] at hi
  rw [hk]
  simp only [fieldE, kappa, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination (-γ) * hi

/-- **EM (43), in the theory's form:** `∇×B = κ (C + ∇×M) + ε_s κ ∂ₜE`. -/
theorem fourth_field_equation (ρs H γ s : K) (k a : Fin 3 → K) (ψ : K) (C M : Fin 3 → K)
    (hγ : γ ≠ 0) (hH : H ≠ 0) (h : vectorCoefficient ρs H γ s k a ψ C M = 0) :
    k ⨯₃ fieldB γ k a
      = kappa γ H • (C + k ⨯₃ M) + (epsS ρs γ * kappa γ H * s) • fieldE γ s k a ψ := by
  rw [epsS_mul_kappa ρs γ H hγ]
  exact fourth_field_equation_reduced ρs H γ s k a ψ C M hH h

/-- **EM (45):** `∂ₜρ + ∇·C = 0` is a consequence of the two Euler–Lagrange equations. -/
theorem continuity (ρs H γ s : K) (k a : Fin 3 → K) (ψ ρ : K) (C M : Fin 3 → K) (hγ : γ ≠ 0)
    (hs : scalarCoefficient ρs γ s k a ψ ρ = 0) (hv : vectorCoefficient ρs H γ s k a ψ C M = 0) :
    s * ρ + k ⬝ᵥ C = 0 := by
  have h0 := congrFun hv 0
  have h1 := congrFun hv 1
  have h2 := congrFun hv 2
  simp [vectorCoefficient, genX, genY, cross_apply, vecHead, vecTail] at h0 h1 h2
  simp [scalarCoefficient, genX, dotProduct, Fin.sum_univ_three] at hs
  have : γ * (s * ρ + k ⬝ᵥ C) = 0 := by
    simp only [dotProduct, Fin.sum_univ_three]
    linear_combination (-s) * hs + k 0 * h0 + k 1 * h1 + k 2 * h2
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hγ
  · exact h

/-- **EM (44):** the four equations in `E`, `B`, for a mode that satisfies the Euler–Lagrange
equations EM (38), (42). -/
theorem four_equations (ρs H γ s : K) (k a : Fin 3 → K) (ψ ρ : K) (C M : Fin 3 → K)
    (hγ : γ ≠ 0) (hρ : ρs ≠ 0) (hH : H ≠ 0)
    (hs : scalarCoefficient ρs γ s k a ψ ρ = 0) (hv : vectorCoefficient ρs H γ s k a ψ C M = 0) :
    k ⬝ᵥ fieldE γ s k a ψ = ρ / epsS ρs γ
      ∧ k ⬝ᵥ fieldB γ k a = 0
      ∧ k ⨯₃ fieldE γ s k a ψ = -(s • fieldB γ k a)
      ∧ k ⨯₃ fieldB γ k a
          = kappa γ H • (C + k ⨯₃ M) + (epsS ρs γ * kappa γ H * s) • fieldE γ s k a ψ := by
  refine ⟨first_field_equation ρs γ s k a ψ ρ hγ hρ hs, div_fieldB γ k a, curl_fieldE γ s k a ψ, ?_⟩
  exact fourth_field_equation ρs H γ s k a ψ C M hγ hH hv

end

end AbstractPhysics.ClassicalPhysics.Electromagnetism
