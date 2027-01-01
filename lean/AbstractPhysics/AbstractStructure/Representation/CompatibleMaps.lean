import Mathlib

/-!
# Compatible maps

Node of the theory: `AbstractStructure.Representation`.
-/

namespace AbstractPhysics.AbstractStructure.Representation

section

theorem readings_agree_of_compatible {τ α β γ : Type*} (F : α → β) (U : τ → α → α) (V : τ → β → β)
    (O₁ : α → γ) (O₂ : β → γ) (hF : ∀ t x, F (U t x) = V t (F x)) (hO : ∀ x, O₁ x = O₂ (F x)) :
    ∀ t x, O₁ (U t x) = O₂ (V t (F x)) := fun t x => by rw [hO, hF]

theorem readings_agree_iterate {α β γ : Type*} (F : α → β) (U : α → α) (V : β → β) (O₁ : α → γ) (O₂ : β → γ)
    (hF : ∀ x, F (U x) = V (F x)) (hO : ∀ x, O₁ x = O₂ (F x)) (n : ℕ) (x : α) :
    O₁ (U^[n] x) = O₂ (V^[n] (F x)) := by
  have h : ∀ n x, F (U^[n] x) = V^[n] (F x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hF]
  rw [hO, h]

theorem compatible_not_of_readings_agree :
    ∃ (F : Bool × Bool → Bool × Bool) (U V : Bool × Bool → Bool × Bool) (O₁ O₂ : Bool × Bool → Bool),
      (∀ x, O₁ x = O₂ (F x)) ∧ (∀ n x, O₁ (U^[n] x) = O₂ (V^[n] (F x))) ∧ ¬ ∀ x, F (U x) = V (F x) := by
  refine ⟨id, id, fun p => (p.1, !p.2), Prod.fst, Prod.fst, fun _ => rfl, ?_, ?_⟩
  · intro n x
    have h : ∀ n (p : Bool × Bool), ((fun p : Bool × Bool => (p.1, !p.2))^[n] p).1 = p.1 := by
      intro n; induction n with
      | zero => intro p; rfl
      | succ k ih => intro p; rw [Function.iterate_succ_apply, ih]
    simp [h]
  · intro h; have := h (true, true); simp at this

theorem equal_readings_not_injective :
    ∃ (F : Bool → Unit) (O₁ : Bool → Unit) (O₂ : Unit → Unit), (∀ x, O₁ x = O₂ (F x)) ∧ ¬ Function.Injective F :=
  ⟨fun _ => (), fun _ => (), id, fun _ => rfl, fun h => by have := @h true false rfl; simp at this⟩

end

end AbstractPhysics.AbstractStructure.Representation
