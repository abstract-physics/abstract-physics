import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Retained action

Node of the theory: `AbstractStructure.Equality`.
-/

namespace AbstractPhysics.AbstractStructure.Equality

section

/-- §1.4: if the correspondences have identities, inverses and composition, then
"there is a correspondence from `y` to `x`" is an equivalence relation.
(Associativity and the unit laws of the composition are not needed for this.) -/
theorem groupoid_gives_equivalence {α : Type} (U : α → α → Type)
    (ident : ∀ x, U x x) (inv : ∀ {x y}, U x y → U y x)
    (comp : ∀ {x y z}, U x y → U y z → U x z) :
    Equivalence (fun x y => Nonempty (U y x)) :=
  ⟨fun x => ⟨ident x⟩, fun ⟨u⟩ => ⟨inv u⟩, fun ⟨u⟩ ⟨v⟩ => ⟨comp v u⟩⟩

/-- The relation of the example: the first coordinates coincide. -/
def SameFirst (p q : ℝ × ℝ) : Prop := p.1 = q.1

/-- The vertical translation `U_s (a, b) = (a, b + s)`. -/
def vshift (s : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + s)

/-- §1.4, the example on `ℝ²`. For `Y = (a, b)` and `X_s = U_s Y`:
the relation is compatible with addition and scalar multiplication; `X_s ≐ Y`;
`U_t ∘ U_s = U_{s+t}`; `U_{-s}` inverts `U_s`; the second coordinate of `X_s` changes at unit
rate and the first (the quotient reading `π`) at rate zero. -/
theorem vertical_translation_example (a b : ℝ) :
    (∀ p p' q q' : ℝ × ℝ, SameFirst p p' → SameFirst q q' → SameFirst (p + q) (p' + q')) ∧
    (∀ (c : ℝ) (p p' : ℝ × ℝ), SameFirst p p' → SameFirst (c • p) (c • p')) ∧
    (∀ s, SameFirst (vshift s (a, b)) (a, b)) ∧
    (∀ s t, vshift t (vshift s (a, b)) = vshift (s + t) (a, b)) ∧
    (∀ s, vshift (-s) (vshift s (a, b)) = (a, b)) ∧
    (∀ s, HasDerivAt (fun s => (vshift s (a, b)).2) 1 s) ∧
    (∀ s, HasDerivAt (fun s => (vshift s (a, b)).1) 0 s) := by
  refine ⟨?_, ?_, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro p p' q q' h₁ h₂
    simp only [SameFirst, Prod.fst_add] at *
    rw [h₁, h₂]
  · intro c p p' h
    simp only [SameFirst, Prod.smul_fst] at *
    rw [h]
  · intro s t
    simp [vshift, add_assoc]
  · intro s
    simp [vshift]
  · intro s
    simpa [vshift] using (hasDerivAt_id s).const_add b
  · intro s
    simpa [vshift] using hasDerivAt_const s a

end

end AbstractPhysics.AbstractStructure.Equality
