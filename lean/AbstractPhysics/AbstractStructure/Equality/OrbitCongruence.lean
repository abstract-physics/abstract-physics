import Mathlib.Tactic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import AbstractPhysics.AbstractStructure.Equality.Stationarity

/-!
# Orbit congruence

Node of the theory: `AbstractStructure.Equality`.
-/

namespace AbstractPhysics.AbstractStructure.Equality

section

set_option linter.style.header false

open Matrix

/-- The orbit relation of a group action is an equivalence. -/
theorem orbit_congruence (G : Type*) [Group G] (α : Type*) [MulAction G α] :
    Equivalence (fun x y : α => ∃ g : G, g • x = y) := by
  refine ⟨fun x => ⟨1, one_smul G x⟩, ?_, ?_⟩
  · rintro x y ⟨g, rfl⟩
    exact ⟨g⁻¹, inv_smul_smul g x⟩
  · rintro x y z ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨h * g, mul_smul h g x⟩

/-- A functional unchanged by the action depends only on the class. -/
theorem orbit_invariant_respects (G : Type*) [Group G] (α : Type*) [MulAction G α] (S : α → ℝ)
    (hS : ∀ (g : G) (x : α), S (g • x) = S x) (x y : α) (h : ∃ g : G, g • x = y) : S x = S y := by
  obtain ⟨g, rfl⟩ := h
  exact (hS g x).symm

/-- **Stationarity along the class.** For a functional unchanged by the action and a curve
`s ↦ g(s) • x` inside one orbit, the functional is constant and its derivative is zero. -/
theorem orbit_invariant_stationary (G : Type) [Group G] (α : Type) [MulAction G α] (S : α → ℝ)
    (hS : ∀ (g : G) (x : α), S (g • x) = S x) (x : α) (g : ℝ → G) :
    (∀ s, S (g s • x) = S (g 0 • x)) ∧ HasDerivAt (fun s => S (g s • x)) 0 0 := by
  refine class_invariant_stationary (fun a b : α => ∃ k : G, k • a = b) S
    (fun a b h => orbit_invariant_respects G α S hS a b h) (fun s => g s • x) ?_
  intro s
  refine ⟨g 0 * (g s)⁻¹, ?_⟩
  rw [mul_smul, inv_smul_smul]

/-- **The class of the rotation freedom is the metric.** If `Rᵀ R = 1` then `(R H)ᵀ (R H) = Hᵀ H`;
conversely, for invertible `H`, equal metrics give `H' = R H` with `Rᵀ R = 1`. -/
theorem rotation_class_is_metric {n : ℕ} (H H' : Matrix (Fin n) (Fin n) ℝ) :
    (∀ R : Matrix (Fin n) (Fin n) ℝ, Rᵀ * R = 1 → (R * H)ᵀ * (R * H) = Hᵀ * H) ∧
    (IsUnit H.det → H'ᵀ * H' = Hᵀ * H →
      ∃ R : Matrix (Fin n) (Fin n) ℝ, Rᵀ * R = 1 ∧ H' = R * H) := by
  constructor
  · intro R hR
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR, Matrix.one_mul]
  · intro hH hG
    refine ⟨H' * H⁻¹, ?_, ?_⟩
    · have hHt : IsUnit Hᵀ.det := by rwa [Matrix.det_transpose]
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc H'ᵀ, hG, Matrix.mul_assoc,
        Matrix.mul_nonsing_inv H hH, Matrix.mul_one, Matrix.transpose_nonsing_inv,
        Matrix.nonsing_inv_mul Hᵀ hHt]
    · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul H hH, Matrix.mul_one]

/-- **A rotation at first order.** With `W` skew, the first-order change `D ↦ D + W` shifts the
antisymmetric part by `W` and leaves the symmetric part. -/
theorem rotation_shifts_antisymmetric_part {n : ℕ} (D W : Matrix (Fin n) (Fin n) ℝ)
    (hW : Wᵀ = -W) :
    ((D + W) - (D + W)ᵀ) = (D - Dᵀ) + (2 : ℝ) • W ∧ ((D + W) + (D + W)ᵀ) = D + Dᵀ := by
  constructor
  · rw [Matrix.transpose_add, hW, two_smul]; abel
  · rw [Matrix.transpose_add, hW]; abel

/-- The product behind the first-order statement: `(1 + W)(1 + D) − 1 = D + W + W D`. -/
theorem rotation_product_expansion {n : ℕ} (D W : Matrix (Fin n) (Fin n) ℝ) :
    (1 + W) * (1 + D) - 1 = D + W + W * D := by
  noncomm_ring

/-- **The congruence of uniform states, stationarity along the class** (note D39). If a
functional is unchanged by `q ↦ Aᵀ q A` for every invertible `A`, then along every curve of
invertible matrices its derivative vanishes. -/
theorem uniform_states_stationary {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hS : ∀ A q : Matrix (Fin n) (Fin n) ℝ, IsUnit A.det → S (Aᵀ * q * A) = S q)
    (q : Matrix (Fin n) (Fin n) ℝ) (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ s, IsUnit (A s).det) :
    HasDerivAt (fun s => S ((A s)ᵀ * q * A s)) 0 0 := by
  have h : (fun s => S ((A s)ᵀ * q * A s)) = fun _ => S q := funext fun s => hS (A s) q (hA s)
  rw [h]
  exact hasDerivAt_const _ _

/-- The combination `a₁ ∇Φ + a₂ ∂ₜA` changes under the shift by `(a₂ - a₁) c`, `c` the mixed
derivative of the shift function; it is unchanged for every `c` iff `a₁ = a₂`. -/
theorem potential_combination (a₁ a₂ : ℝ) : (∀ c : ℝ, a₁ * (-c) + a₂ * c = 0) ↔ a₁ = a₂ := by
  constructor
  · intro h
    have := h 1
    linarith
  · intro h c
    rw [h]; ring

/-- **The density of the uniform states.** If `f (Aᵀ q A) = |det A| f q` for all `A`, then on the
orbit of `q₀`: `f (Θᵀ q₀ Θ) = |det Θ| f q₀` — one number. -/
theorem uniform_density_on_orbit {n : ℕ} (f : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (hf : ∀ A q : Matrix (Fin n) (Fin n) ℝ, f (Aᵀ * q * A) = |A.det| * f q)
    (q₀ Θ : Matrix (Fin n) (Fin n) ℝ) : f (Θᵀ * q₀ * Θ) = |Θ.det| * f q₀ :=
  hf Θ q₀

/-- The square root of the absolute determinant is such a density. -/
theorem sqrt_det_is_uniform_density {n : ℕ} (A q : Matrix (Fin n) (Fin n) ℝ) :
    Real.sqrt |(Aᵀ * q * A).det| = |A.det| * Real.sqrt |q.det| := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have h : |A.det * q.det * A.det| = |A.det| ^ 2 * |q.det| := by
    rw [abs_mul, abs_mul]; ring
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]

/-- The converse of `orbit_invariant_respects`: a functional that depends only on the class is
unchanged by the action. With it, "unchanged by the action" holds exactly when the functional
depends only on the class. -/
theorem orbit_invariant_respects_converse (G : Type*) [Group G] (α : Type*) [MulAction G α]
    (S : α → ℝ) (h : ∀ x y : α, (∃ g : G, g • x = y) → S x = S y) :
    ∀ (g : G) (x : α), S (g • x) = S x :=
  fun g x => (h x (g • x) ⟨g, rfl⟩).symm

/-- `orbit_invariant_stationary` for types in any universe (the statement above is for `Type`,
through `class_invariant_stationary`). -/
theorem orbit_invariant_stationary_univ (G : Type*) [Group G] (α : Type*) [MulAction G α]
    (S : α → ℝ) (hS : ∀ (g : G) (x : α), S (g • x) = S x) (x : α) (g : ℝ → G) :
    (∀ s, S (g s • x) = S (g 0 • x)) ∧ HasDerivAt (fun s => S (g s • x)) 0 0 := by
  have h : ∀ s, S (g s • x) = S (g 0 • x) := fun s => by rw [hS, hS]
  refine ⟨h, ?_⟩
  have e : (fun s => S (g s • x)) = fun _ => S (g 0 • x) := funext h
  rw [e]
  exact hasDerivAt_const _ _

end

end AbstractPhysics.AbstractStructure.Equality
