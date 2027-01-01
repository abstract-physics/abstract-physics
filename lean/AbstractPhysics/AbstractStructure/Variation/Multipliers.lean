import Mathlib

/-!
# Multipliers

Node of the theory: `AbstractStructure.Variation`.
-/

namespace AbstractPhysics.AbstractStructure.Variation

section

open Matrix Finset

open scoped ComplexOrder MatrixOrder

variable {k X A V V' : Type*} [CommRing k] [AddCommGroup A] [Module k A]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- I.05.T03, projection. For the action `S (x, y) = p (F x) y` with first variation in `x` given by
`D x`, a pair is stationary when `p (F x) y' = 0` for every `y'` (the variation in the multiplier) and
`p (D x h) y = 0` for every `h` (the variation in `x`). If the pairing separates the points of `V`, the
first members of the stationary pairs are exactly the solutions of `F x = 0`. -/
theorem multiplier_projection (p : V →ₗ[k] V' →ₗ[k] k) (hp : ∀ v : V, (∀ y : V', p v y = 0) → v = 0)
    (F : X → V) (D : X → A →ₗ[k] V) :
    {x : X | ∃ y : V', (∀ y' : V', p (F x) y' = 0) ∧ ∀ h : A, p (D x h) y = 0} = {x : X | F x = 0} := by
  ext x
  constructor
  · rintro ⟨y, hF, -⟩
    exact hp _ hF
  · intro hF
    have hF' : F x = 0 := hF
    exact ⟨0, fun y' => by rw [hF']; simp, fun h => by simp⟩

/-- I.05.T03, existence. The multiplier zero satisfies the equation of the variation in `x`, for any
first variation. -/
theorem multiplier_zero_stationary (p : V →ₗ[k] V' →ₗ[k] k) (Dx : A →ₗ[k] V) :
    ∀ h : A, p (Dx h) 0 = 0 := by
  intro h
  simp

/-- I.05.T03. Where the first variation `D x` is onto and the pairing separates the multipliers, the only
multiplier of a stationary pair is zero. -/
theorem multiplier_unique (p : V →ₗ[k] V' →ₗ[k] k) (hp : ∀ y : V', (∀ v : V, p v y = 0) → y = 0)
    (Dx : A →ₗ[k] V) (hD : Function.Surjective Dx) (y : V') :
    (∀ h : A, p (Dx h) y = 0) ↔ y = 0 := by
  constructor
  · intro h
    apply hp
    intro v
    obtain ⟨a, rfl⟩ := hD v
    exact h a
  · rintro rfl h
    simp

/-- Where the first variation is not onto the multiplier is not unique: for `F x = x²` at `x = 0` over
the reals, `F 0 = 0`, the first variation is zero, and `S (x, y) = y x²` is stationary in `x` at `0` for
every multiplier `y`. -/
theorem multiplier_not_unique_example :
    (0 : ℝ) ^ 2 = 0 ∧ HasDerivAt (fun x : ℝ => x ^ 2) 0 0 ∧
    ∀ y : ℝ, HasDerivAt (fun x : ℝ => y * x ^ 2) 0 0 := by
  have h : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
    simpa using hasDerivAt_pow 2 (0 : ℝ)
  refine ⟨by norm_num, h, fun y => ?_⟩
  simpa using h.const_mul y

end

end AbstractPhysics.AbstractStructure.Variation
