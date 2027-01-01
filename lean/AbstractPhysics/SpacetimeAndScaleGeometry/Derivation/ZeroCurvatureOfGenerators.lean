import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Zero curvature of generators

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

/-- (C1.2a). In a ring with two maps obeying the rule of Leibniz, let `G` have a right inverse and
satisfy `D₁ G = B₁ * G`, `D₂ G = B₂ * G`. If the two maps commute on `G`, the coefficients satisfy
the zero-curvature relation. -/
theorem generators_zero_curvature {A : Type*} [Ring A] (D₁ D₂ : A → A)
    (h₁ : ∀ a b, D₁ (a * b) = D₁ a * b + a * D₁ b)
    (h₂ : ∀ a b, D₂ (a * b) = D₂ a * b + a * D₂ b)
    (G Ginv B₁ B₂ : A) (hinv : G * Ginv = 1)
    (e₁ : D₁ G = B₁ * G) (e₂ : D₂ G = B₂ * G)
    (hc : D₁ (D₂ G) = D₂ (D₁ G)) :
    D₁ B₂ - D₂ B₁ - (B₁ * B₂ - B₂ * B₁) = 0 := by
  have k₁ : D₁ (D₂ G) = (D₁ B₂ + B₂ * B₁) * G := by
    rw [e₂, h₁, e₁]; noncomm_ring
  have k₂ : D₂ (D₁ G) = (D₂ B₁ + B₁ * B₂) * G := by
    rw [e₁, h₂, e₂]; noncomm_ring
  have k : (D₁ B₂ - D₂ B₁ - (B₁ * B₂ - B₂ * B₁)) * G = 0 := by
    have e : (D₁ B₂ + B₂ * B₁) * G = (D₂ B₁ + B₁ * B₂) * G := by rw [← k₁, ← k₂, hc]
    calc (D₁ B₂ - D₂ B₁ - (B₁ * B₂ - B₂ * B₁)) * G
        = (D₁ B₂ + B₂ * B₁) * G - (D₂ B₁ + B₁ * B₂) * G := by noncomm_ring
      _ = 0 := by rw [e, sub_self]
  calc D₁ B₂ - D₂ B₁ - (B₁ * B₂ - B₂ * B₁)
      = (D₁ B₂ - D₂ B₁ - (B₁ * B₂ - B₂ * B₁)) * (G * Ginv) := by rw [hinv, mul_one]
    _ = ((D₁ B₂ - D₂ B₁ - (B₁ * B₂ - B₂ * B₁)) * G) * Ginv := by rw [mul_assoc]
    _ = 0 := by rw [k, zero_mul]

/-- C1.6, first part. If `D M = K * M` with `K` constant (`D K = 0`), then `D (D M) = K * K * M`:
the second principle with zero linear term and source `K * K`. -/
theorem constant_generator_second_order {A : Type*} [Ring A] (D : A → A)
    (hL : ∀ a b, D (a * b) = D a * b + a * D b) (M K : A)
    (e : D M = K * M) (hK : D K = 0) : D (D M) = K * K * M := by
  rw [e, hL, hK, e]; noncomm_ring

/-- The reflection of the one direction of space: `diag(1, -1)`. -/
abbrev spaceReflection : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- The theory's 01b (6): a generator with `R K R = -K` has zero diagonal entries. -/
theorem reflection_generator_offdiag (K : Matrix (Fin 2) (Fin 2) ℝ)
    (h : spaceReflection * K * spaceReflection = -K) : K 0 0 = 0 ∧ K 1 1 = 0 := by
  have h00 := congrFun (congrFun h 0) 0
  have h11 := congrFun (congrFun h 1) 1
  simp [spaceReflection, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at h00 h11
  constructor <;> linarith

/-- The theory's 01b (7): the square of such a generator is the scalar `K 0 1 * K 1 0`. -/
theorem reflection_generator_sq (K : Matrix (Fin 2) (Fin 2) ℝ)
    (h : spaceReflection * K * spaceReflection = -K) :
    K * K = (K 0 1 * K 1 0) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨h0, h1⟩ := reflection_generator_offdiag K h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1, mul_comm]

/-- Its trace is zero (so that, by the determinant formula, the map it generates has determinant
one). -/
theorem reflection_generator_trace (K : Matrix (Fin 2) (Fin 2) ℝ)
    (h : spaceReflection * K * spaceReflection = -K) : K.trace = 0 := by
  obtain ⟨h0, h1⟩ := reflection_generator_offdiag K h
  simp [Matrix.trace, Fin.sum_univ_two, h0, h1]

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
