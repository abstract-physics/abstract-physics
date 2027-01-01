import Mathlib.Tactic
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ZeroCurvatureOfGenerators

/-!
# Distortion coefficients

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

/-- C3.1, the annihilation form: for any object satisfying
the two instances, with maps that commute on it, the incompatibility of the coefficients annihilates
the object. No invertibility is used. -/
theorem row_system_annihilates {A : Type*} [CommRing A] (D₁ D₂ : A → A)
    (h₁ : ∀ a b, D₁ (a * b) = D₁ a * b + a * D₁ b)
    (h₂ : ∀ a b, D₂ (a * b) = D₂ a * b + a * D₂ b)
    (G B₁ B₂ : A) (e₁ : D₁ G = B₁ * G) (e₂ : D₂ G = B₂ * G)
    (hc : D₁ (D₂ G) = D₂ (D₁ G)) :
    (D₁ B₂ - D₂ B₁) * G = 0 := by
  have k₁ : D₁ (D₂ G) = (D₁ B₂ + B₂ * B₁) * G := by rw [e₂, h₁, e₁]; ring
  have k₂ : D₂ (D₁ G) = (D₂ B₁ + B₁ * B₂) * G := by rw [e₁, h₂, e₂]; ring
  have e : (D₁ B₂ + B₂ * B₁) * G = (D₂ B₁ + B₁ * B₂) * G := by rw [← k₁, ← k₂, hc]
  linear_combination e

/-- C3.1 (a). -/
theorem row_system_compatible {A : Type*} [CommRing A] (D₁ D₂ : A → A)
    (h₁ : ∀ a b, D₁ (a * b) = D₁ a * b + a * D₁ b)
    (h₂ : ∀ a b, D₂ (a * b) = D₂ a * b + a * D₂ b)
    (G Ginv B₁ B₂ : A) (hinv : G * Ginv = 1)
    (e₁ : D₁ G = B₁ * G) (e₂ : D₂ G = B₂ * G)
    (hc : D₁ (D₂ G) = D₂ (D₁ G)) :
    D₁ B₂ = D₂ B₁ := by
  have h := generators_zero_curvature D₁ D₂ h₁ h₂ G Ginv B₁ B₂ hinv e₁ e₂ hc
  have hcomm : B₁ * B₂ - B₂ * B₁ = 0 := by ring
  rw [hcomm, sub_zero] at h
  exact sub_eq_zero.mp h

/-- If the coefficients of a row are incompatible, no invertible object satisfies both instances
(with maps that commute on it). -/
theorem row_system_obstruction {A : Type*} [CommRing A] (D₁ D₂ : A → A)
    (h₁ : ∀ a b, D₁ (a * b) = D₁ a * b + a * D₁ b)
    (h₂ : ∀ a b, D₂ (a * b) = D₂ a * b + a * D₂ b)
    (B₁ B₂ : A) (hα : D₁ B₂ ≠ D₂ B₁) :
    ¬ ∃ G Ginv : A, G * Ginv = 1 ∧ D₁ G = B₁ * G ∧ D₂ G = B₂ * G ∧ D₁ (D₂ G) = D₂ (D₁ G) := by
  rintro ⟨G, Ginv, hinv, e₁, e₂, hc⟩
  exact hα (row_system_compatible D₁ D₂ h₁ h₂ G Ginv B₁ B₂ hinv e₁ e₂ hc)

/-- Two invertible solutions of one instance: the map annihilates their ratio. -/
theorem row_system_solutions_ratio {A : Type*} [CommRing A] (D : A → A)
    (h : ∀ a b, D (a * b) = D a * b + a * D b)
    (G Ginv G' B : A) (hinv : G * Ginv = 1) (e : D G = B * G) (e' : D G' = B * G') :
    D (G' * Ginv) = 0 := by
  have h1 : D (1 : A) = 0 := by
    have := h 1 1
    simp at this
    exact this
  have hGinv : D Ginv = -(B * Ginv) := by
    have := h G Ginv
    rw [hinv, h1, e] at this
    have h2 : Ginv * (B * G * Ginv + G * D Ginv) = Ginv * 0 := by rw [← this]
    have h3 : Ginv * (B * G * Ginv + G * D Ginv) = B * Ginv * (G * Ginv) + (G * Ginv) * D Ginv := by
      ring
    rw [h3, hinv, mul_one, one_mul, mul_zero] at h2
    linear_combination h2
  rw [h, e', hGinv]
  ring

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
