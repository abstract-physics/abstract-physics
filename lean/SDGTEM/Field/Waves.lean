import SDGTEM.Field.Equations
import Mathlib.Data.Complex.Basic

/-!
# SDGT-EM: free waves (EM (61)–(67))

Inputs: the Euler–Lagrange equation EM (42) without sources, in the representation `ψ = 0`,
`∇·a = 0` (EM §11: "choose the compatible gauge `ψ = 0`, `∇·a = 0` locally, or work with the
transverse generator").

* EM (63): for a transverse generator the equation is `(ρ_s ∂ₜ² − H ∇²) a = 0`.
* EM (65), (66): on a plane wave `exp(i(k_r·r − ω t))` the factor is `−(ρ_s ω² − H |k_r|²)`,
  so a non-zero amplitude requires `ω² = (H/ρ_s)|k_r|²`.
* EM (67): `B₀ = k_r × E₀ / ω`, and both amplitudes are transverse.
* EM (66): `1/(ε_s κ) = H/ρ_s`.

The relation between `ω` and `k_r` proved here is a property of the free field of this branch.
It is derived, not assumed, and it is not a relation between the basic spectral parameters of a
physical state (the theory: `ω_EM` "is the spectral frequency of this propagating wave, not
automatically the independently identified characteristic frequency in the temporal-deformation
law").
-/

open Matrix

namespace SDGTEM

section General
variable {R : Type*} [CommRing R]

/-- **EM (63):** for a transverse generator (`k·a = 0`) with `ψ = 0` and no sources, the
Euler–Lagrange expression EM (41) is `−(ρ_s s² − H k·k) a`. -/
theorem free_transverse (ρs H γ s : R) (k a : Fin 3 → R) (hT : k ⬝ᵥ a = 0) :
    vectorCoefficient ρs H γ s k a 0 0 0 = -((ρs * s ^ 2 - H * (k ⬝ᵥ k)) • a) := by
  simp only [vectorCoefficient, genX, genY, cross_cross_self, hT]
  ext i; simp; ring

/-- Hence a transverse mode solves the free equation when `ρ_s s² = H k·k` (EM (63)). -/
theorem free_transverse_solves (ρs H γ s : R) (k a : Fin 3 → R) (hT : k ⬝ᵥ a = 0)
    (hd : ρs * s ^ 2 = H * (k ⬝ᵥ k)) : vectorCoefficient ρs H γ s k a 0 0 0 = 0 := by
  rw [free_transverse ρs H γ s k a hT, hd]; simp

/-- With `ψ = 0`, no charge and a transverse generator the scalar equation EM (38) holds. -/
theorem free_scalar (ρs γ s : R) (k a : Fin 3 → R) (hT : k ⬝ᵥ a = 0) :
    scalarCoefficient ρs γ s k a 0 0 = 0 := by
  have : k ⬝ᵥ genX s k a 0 = s * (k ⬝ᵥ a) := by
    simp [genX, dotProduct, Fin.sum_univ_three]; ring
  simp [scalarCoefficient, this, hT]

/-- EM (67): the field amplitudes of a transverse generator are transverse. -/
theorem transverse_fields (γ s : R) (k a : Fin 3 → R) (hT : k ⬝ᵥ a = 0) :
    k ⬝ᵥ fieldE γ s k a 0 = 0 ∧ k ⬝ᵥ fieldB γ k a = 0 := by
  refine ⟨?_, div_fieldB γ k a⟩
  have : k ⬝ᵥ fieldE γ s k a 0 = -(γ * s * (k ⬝ᵥ a)) := by
    simp [fieldE, genX, dotProduct, Fin.sum_univ_three]; ring
  rw [this, hT]; simp

/-- **EM (62) for `E`, per mode:** from `∇×E = −∂ₜB`, `∇×B = c ∂ₜE` (`c = ε_s κ`, no sources)
and `∇·E = 0`: `∇²E = c ∂ₜ²E`. -/
theorem wave_equation_E (c s : R) (k E B : Fin 3 → R) (hF : k ⨯₃ E = -(s • B))
    (hA : k ⨯₃ B = (c * s) • E) (hT : k ⬝ᵥ E = 0) : (k ⬝ᵥ k) • E = (c * s ^ 2) • E := by
  have h := cross_cross_self k E
  rw [hF, map_neg, map_smul, hA, hT] at h
  ext i
  have hi := congrFun h i
  simp at hi ⊢
  linear_combination -hi

/-- **EM (62) for `B`, per mode:** likewise with `∇·B = 0`. -/
theorem wave_equation_B (c s : R) (k E B : Fin 3 → R) (hF : k ⨯₃ E = -(s • B))
    (hA : k ⨯₃ B = (c * s) • E) (hT : k ⬝ᵥ B = 0) : (k ⬝ᵥ k) • B = (c * s ^ 2) • B := by
  have h := cross_cross_self k B
  rw [hA, map_smul, hF, hT] at h
  ext i
  have hi := congrFun h i
  simp at hi ⊢
  linear_combination -hi

/-- EM (67), third relation, for real amplitudes: from `ω B₀ = k_r × E₀` and `k_r·E₀ = 0`:
`ω² |B₀|² = |k_r|² |E₀|²`; with `ω² = c_EM² |k_r|²` this is `|B₀| = |E₀|/c_EM`. -/
theorem amplitude_norms (ω : R) (kr E B : Fin 3 → R) (h : ω • B = kr ⨯₃ E)
    (hT : kr ⬝ᵥ E = 0) : ω ^ 2 * (B ⬝ᵥ B) = (kr ⬝ᵥ kr) * (E ⬝ᵥ E) := by
  have h1 : (ω • B) ⬝ᵥ (ω • B) = ω ^ 2 * (B ⬝ᵥ B) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [← h1, h, cross_norm_sq, hT]; ring

end General

section PlaneWave

/-- **EM (65):** on a plane wave, `s = −i ω`, `k = i k_r`: `ρ_s s² − H k·k = −(ρ_s ω² − H |k_r|²)`. -/
theorem planeWave_factor (ρs H ω : ℝ) (kr : Fin 3 → ℝ) :
    (ρs : ℂ) * (-Complex.I * ω) ^ 2 - H * ((fun i => Complex.I * kr i) ⬝ᵥ fun i => Complex.I * kr i)
      = -((ρs * ω ^ 2 - H * (kr ⬝ᵥ kr) : ℝ) : ℂ) := by
  simp only [dotProduct, Fin.sum_univ_three]
  push_cast
  linear_combination ((ρs : ℂ) * ω ^ 2 - H * (kr 0 * kr 0 + kr 1 * kr 1 + kr 2 * kr 2)) * Complex.I_sq

/-- **EM (66):** `ρ_s ω² = H |k_r|²` written as `ω² = (H/ρ_s)|k_r|²` (one division; the step from a
non-zero amplitude is `nonzero_amplitude_dispersion`). -/
theorem dispersion (ρs H ω : ℝ) (kr : Fin 3 → ℝ) (hρ : ρs ≠ 0)
    (h : ρs * ω ^ 2 - H * (kr ⬝ᵥ kr) = 0) : ω ^ 2 = H / ρs * (kr ⬝ᵥ kr) := by
  field_simp; linarith

/-- **EM (67):** from EM (27) on a plane wave, `ω B₀ = k_r × E₀`. -/
theorem planeWave_amplitudes (ω : ℝ) (kr : Fin 3 → ℝ) (E B : Fin 3 → ℂ)
    (h : (fun i => Complex.I * kr i) ⨯₃ E = -((-Complex.I * ω) • B)) :
    (ω : ℂ) • B = (fun i => (kr i : ℂ)) ⨯₃ E := by
  ext i
  have hi := congrFun h i
  fin_cases i <;> simp [cross_apply] at hi ⊢ <;>
    exact mul_left_cancel₀ Complex.I_ne_zero (by linear_combination -hi)

end PlaneWave

/-- **EM (63) → (65), (66):** a transverse mode with non-zero amplitude that satisfies the free
equation has `ρ_s s² = H k·k`. -/
theorem nonzero_amplitude_dispersion {K : Type*} [Field K] (ρs H γ s : K) (k a : Fin 3 → K)
    (hT : k ⬝ᵥ a = 0) (ha : a ≠ 0) (h : vectorCoefficient ρs H γ s k a 0 0 0 = 0) :
    ρs * s ^ 2 = H * (k ⬝ᵥ k) := by
  rw [free_transverse ρs H γ s k a hT, neg_eq_zero, smul_eq_zero] at h
  rcases h with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h ha

/-- **EM (66):** `1/(ε_s κ) = H/ρ_s`, the square of the characteristic speed `c_EM`. -/
theorem characteristic_speed_sq {K : Type*} [Field K] (ρs γ H : K) (hγ : γ ≠ 0) (hρ : ρs ≠ 0)
    (hH : H ≠ 0) : 1 / (epsS ρs γ * kappa γ H) = H / ρs := by
  rw [epsS_mul_kappa ρs γ H hγ]; field_simp

end SDGTEM
