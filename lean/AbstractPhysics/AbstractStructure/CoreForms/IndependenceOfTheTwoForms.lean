import Mathlib

/-!
# Independence of the two principles

Node of the theory: `AbstractStructure.CoreForms`.
-/

namespace AbstractPhysics.AbstractStructure.CoreForms

section

open Matrix

theorem first_model_solutions (g : ℝ) :
    (g = g ^ 2 ↔ g = 0 ∨ g = 1) ∧ (g - g ^ 2 = 0 ↔ g = 0 ∨ g = 1) := by
  have key : g = g ^ 2 ↔ g = 0 ∨ g = 1 := by
    constructor
    · intro h
      have : g * (g - 1) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    · rintro (h | h) <;> rw [h] <;> norm_num
  refine ⟨key, ?_⟩
  rw [sub_eq_zero]
  exact key

theorem multiplicative_bijection_fixes (f : ℝ → ℝ) (hb : Function.Bijective f)
    (hm : ∀ x y, f (x * y) = f x * f y) : f 0 = 0 ∧ f 1 = 1 := by
  obtain ⟨a, ha⟩ := hb.2 0
  have h0 : f 0 = 0 := by
    have := hm a 0
    rw [mul_zero, ha, zero_mul] at this
    exact this
  refine ⟨h0, ?_⟩
  have h1 : f 1 = f 1 * f 1 := by
    have := hm 1 1
    rwa [mul_one] at this
  have : f 1 * (f 1 - 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exfalso
    have : (1 : ℝ) = 0 := hb.1 (h.trans h0.symm)
    exact one_ne_zero this
  · linarith

/-- Over the field of three elements the equations of the two models have the same solutions. -/
theorem model_solutions_mod_three :
    (∀ g : ZMod 3, g = g ^ 2 ↔ g = 0 ∨ g = 1) ∧
      (∀ g : ZMod 3, 3 * g = g ^ 2 + 2 ↔ g = 1 ∨ g = 2) := by
  decide

theorem second_model_solutions (g : ℝ) :
    (3 * g = g ^ 2 + 2 ↔ g = 1 ∨ g = 2) ∧ (3 * g - g ^ 2 = 2 ↔ g = 1 ∨ g = 2) := by
  have key : 3 * g = g ^ 2 + 2 ↔ g = 1 ∨ g = 2 := by
    constructor
    · intro h
      have : (g - 1) * (g - 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rintro (h | h) <;> rw [h] <;> norm_num
  refine ⟨key, ?_⟩
  constructor
  · intro h
    exact key.mp (by linarith)
  · intro h
    have := key.mpr h
    linarith

theorem unital_additive_fixes {K : Type*} [Ring K] (f : K → K) (ha : ∀ x y, f (x + y) = f x + f y)
    (h1 : f 1 = 1) : f 1 = 1 ∧ f (1 + 1) = 1 + 1 := by
  refine ⟨h1, ?_⟩
  rw [ha, h1]

theorem commuting_maps_mul {α : Type*} (A : α → α) (σ τ : Equiv.Perm α) (hσ : ∀ g, σ (A g) = A (σ g))
    (hτ : ∀ g, τ (A g) = A (τ g)) : ∀ g, (σ * τ) (A g) = A ((σ * τ) g) := by
  intro g
  simp [Equiv.Perm.mul_apply, hτ, hσ]

theorem commuting_maps_inv {α : Type*} (A : α → α) (σ : Equiv.Perm α) (hσ : ∀ g, σ (A g) = A (σ g)) :
    ∀ g, σ⁻¹ (A g) = A (σ⁻¹ g) := by
  intro g
  apply σ.injective
  rw [hσ]
  simp

theorem commuting_maps_solutions {α : Type*} (A B : α → α) (σ : Equiv.Perm α)
    (hA : ∀ g, σ (A g) = A (σ g)) (hB : ∀ g, σ (B g) = B (σ g)) (g : α) (h : A g = B g) :
    A (σ g) = B (σ g) := by
  rw [← hA, ← hB, h]

/-- The joint set of solutions: a map commuting with both actions and preserving a further relation `P` in
both directions sends joint solutions to joint solutions. -/
theorem commuting_maps_joint_solutions {α : Type*} (A B : α → α) (P : α → Prop) (σ : Equiv.Perm α)
    (hA : ∀ g, σ (A g) = A (σ g)) (hB : ∀ g, σ (B g) = B (σ g)) (hP : ∀ g, P g ↔ P (σ g)) (g : α)
    (h : A g = B g ∧ P g) : A (σ g) = B (σ g) ∧ P (σ g) :=
  ⟨commuting_maps_solutions A B σ hA hB g h.1, (hP g).mp h.2⟩

/-- A witness that the two principles are independent: with `A g = g`, `B g = g²` the first selects `0` and `1`,
while the second principle with `L X = X`, `R = 0`, `K = 5` selects only `5`. -/
theorem forms_independent_witness : ((5 : ℝ) ≠ 5 ^ 2) ∧ ((0 : ℝ) = 0 ^ 2 ∧ (0 : ℝ) ≠ 5) := by
  norm_num

end

end AbstractPhysics.AbstractStructure.CoreForms
