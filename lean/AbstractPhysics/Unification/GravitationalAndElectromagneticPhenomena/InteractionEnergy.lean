import Mathlib

/-!
# Interaction energy

Node of the theory: `Unification.GravitationalAndElectromagneticPhenomena`.
-/

namespace AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena

section

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Sources `J₁ J₂`, stationary fields `φ₁ φ₂` (hypotheses), energy `K/2‖φ‖² − J φ`: the field of both
sources together is stationary for `J₁ + J₂`, and the energy together is lower by `K⟪φ₁,φ₂⟫`. -/
theorem interaction_from_stationarity (K : ℝ) (J₁ J₂ : E →ₗ[ℝ] ℝ) (φ₁ φ₂ : E)
    (h₁ : ∀ v, K * inner ℝ φ₁ v = J₁ v) (h₂ : ∀ v, K * inner ℝ φ₂ v = J₂ v) :
    (∀ v, K * inner ℝ (φ₁ + φ₂) v = (J₁ + J₂) v) ∧
    (K / 2 * ‖φ₁ + φ₂‖ ^ 2 - (J₁ + J₂) (φ₁ + φ₂)) - (K / 2 * ‖φ₁‖ ^ 2 - J₁ φ₁)
      - (K / 2 * ‖φ₂‖ ^ 2 - J₂ φ₂) = -(K * inner ℝ φ₁ φ₂) := by
  refine ⟨fun v => ?_, ?_⟩
  · rw [inner_add_left, mul_add, h₁, h₂]; rfl
  · rw [LinearMap.add_apply, ← h₁, ← h₂, ← h₁, ← h₂, norm_add_sq_real, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm φ₁ φ₂]
    ring

/-- The electric sector in the theory's positive energy `ρ/2‖∇ψ‖²`: the energy of two charge
distributions together exceeds the sum by `ρ⟪φ₁,φ₂⟫`; no source term and no negative gradient term. -/
theorem electric_interaction_positive_energy (ρ : ℝ) (φ₁ φ₂ : E) :
    ρ / 2 * ‖φ₁ + φ₂‖ ^ 2 - ρ / 2 * ‖φ₁‖ ^ 2 - ρ / 2 * ‖φ₂‖ ^ 2 = ρ * inner ℝ φ₁ φ₂ := by
  rw [norm_add_sq_real]; ring

end

end AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena

namespace AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena

section

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scalar functional `(K/2)‖φ‖² − K⟪j, φ⟫` (source `j`, in units where the stationary field of the
source is `j` itself): for every `φ` it is its value at `j` plus `(K/2)‖φ − j‖²`. For `K > 0` the
stationary field is the minimum and the on-shell value is `−(K/2)‖j‖²`. -/
theorem scalar_functional_completed (K : ℝ) (j φ : E) :
    K / 2 * ‖φ‖ ^ 2 - K * inner ℝ j φ = -(K / 2) * ‖j‖ ^ 2 + K / 2 * ‖φ - j‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm]; ring

/-- The functional of the energy of the electric sector, `−(ρ/2)‖φ‖² + ρ⟪j, φ⟫`: for every
`φ` it is its value at `j` MINUS `(ρ/2)‖φ − j‖²`. For `ρ > 0` the stationary field is the maximum,
and the functional is not bounded below: it is the static action with the sign reversed, not an
energy; only its stationary value `(ρ/2)‖j‖²` is the energy of the field. -/
theorem potential_functional_completed (ρ : ℝ) (j φ : E) :
    -(ρ / 2) * ‖φ‖ ^ 2 + ρ * inner ℝ j φ = ρ / 2 * ‖j‖ ^ 2 - ρ / 2 * ‖φ - j‖ ^ 2 := by
  rw [norm_sub_sq_real, real_inner_comm]; ring

theorem potential_functional_unbounded_below (ρ : ℝ) (hρ : 0 < ρ) (j : E) (hj : j ≠ 0) (c : ℝ) :
    ∃ φ : E, -(ρ / 2) * ‖φ‖ ^ 2 + ρ * inner ℝ j φ < c := by
  have hn : 0 < ‖j‖ ^ 2 := by positivity
  -- take φ = (1 + t) j with t large
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ρ / 2 * ‖j‖ ^ 2 - ρ / 2 * (t ^ 2 * ‖j‖ ^ 2) < c := by
    refine ⟨|c| + 1 + 2 / (ρ * ‖j‖ ^ 2) * (|c| + 1) + 1, ?_⟩
    set a := ρ / 2 * ‖j‖ ^ 2 with ha
    have ha0 : 0 < a := by positivity
    set t := |c| + 1 + 2 / (ρ * ‖j‖ ^ 2) * (|c| + 1) + 1 with htd
    have e : ρ / 2 * (t ^ 2 * ‖j‖ ^ 2) = a * t ^ 2 := by rw [ha]; ring
    rw [e]
    have hc : -|c| ≤ c := neg_abs_le c
    have h1 : (0:ℝ) ≤ |c| := abs_nonneg c
    have h2 : 0 ≤ 2 / (ρ * ‖j‖ ^ 2) * (|c| + 1) := by positivity
    have ht1 : 1 ≤ t := by rw [htd]; linarith
    have ht2 : (|c| + 1) / a ≤ t := by
      have : (|c| + 1) / a = 2 / (ρ * ‖j‖ ^ 2) * (|c| + 1) := by rw [ha]; field_simp
      rw [this, htd]; linarith
    have ht3 : |c| + 1 ≤ a * t := by rwa [div_le_iff₀ ha0, mul_comm] at ht2
    have ht4 : a * t ≤ a * t ^ 2 := by nlinarith
    nlinarith
  refine ⟨j + t • j, ?_⟩
  rw [potential_functional_completed]
  have : ‖j + t • j - j‖ ^ 2 = t ^ 2 * ‖j‖ ^ 2 := by
    rw [add_sub_cancel_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [this]; exact ht

end

end AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena

namespace AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena

section

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Static energy `(K/2)‖φ‖² − J(φ)` with the source functional of the two sources `J = K⟪φ₁ + φ₂, ·⟫`
(each `φ_i` the stationary field of its source): together lower than apart by `K⟪φ₁, φ₂⟫`. -/
theorem interaction_energy_scalar (K : ℝ) (φ₁ φ₂ : E) :
    (K / 2 * ‖φ₁ + φ₂‖ ^ 2 - K * inner ℝ (φ₁ + φ₂) (φ₁ + φ₂))
      - (K / 2 * ‖φ₁‖ ^ 2 - K * inner ℝ φ₁ φ₁) - (K / 2 * ‖φ₂‖ ^ 2 - K * inner ℝ φ₂ φ₂)
      = -(K * inner ℝ φ₁ φ₂) := by
  rw [norm_add_sq_real, inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm φ₂ φ₁]
  ring

/-- Static energy `−(ρ/2)‖φ‖² + J(φ)`, `J = ρ⟪φ₁ + φ₂, ·⟫`: together higher than apart by `ρ⟪φ₁, φ₂⟫`. -/
theorem interaction_energy_potential (ρ : ℝ) (φ₁ φ₂ : E) :
    (-(ρ / 2) * ‖φ₁ + φ₂‖ ^ 2 + ρ * inner ℝ (φ₁ + φ₂) (φ₁ + φ₂))
      - (-(ρ / 2) * ‖φ₁‖ ^ 2 + ρ * inner ℝ φ₁ φ₁) - (-(ρ / 2) * ‖φ₂‖ ^ 2 + ρ * inner ℝ φ₂ φ₂)
      = ρ * inner ℝ φ₁ φ₂ := by
  rw [norm_add_sq_real, inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm φ₂ φ₁]
  ring

end

end AbstractPhysics.Unification.GravitationalAndElectromagneticPhenomena
