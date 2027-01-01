import Mathlib.Tactic

/-!
# Laws

Node of the theory: `AbstractStructure.Equality`.
-/

namespace AbstractPhysics.AbstractStructure.Equality

section

/-- A signature: the specified basic operations with their numbers of arguments. -/
structure Signature where
  /-- the names of the basic operations -/
  Op : Type
  /-- the number of arguments of each -/
  arity : Op → ℕ

/-- Expressions built from variables and the basic operations. -/
inductive Term (S : Signature) (V : Type) where
  | var : V → Term S V
  | app : (o : S.Op) → (Fin (S.arity o) → Term S V) → Term S V

/-- The value of an expression, given the operations on `α` and values of the variables. -/
def Term.eval {S : Signature} {V α : Type} (I : (o : S.Op) → (Fin (S.arity o) → α) → α)
    (ρ : V → α) : Term S V → α
  | .var v => ρ v
  | .app o ts => I o (fun i => (ts i).eval I ρ)

/-- `r` is compatible with the basic operations: equal inputs give equal outputs. -/
def Compatible {S : Signature} {α : Type} (r : α → α → Prop)
    (I : (o : S.Op) → (Fin (S.arity o) → α) → α) : Prop :=
  ∀ (o : S.Op) (a b : Fin (S.arity o) → α), (∀ i, r (a i) (b i)) → r (I o a) (I o b)

/-- §1.2: compatibility with each basic operation extends to every expression: replacing the
inputs by abstractly equal ones gives an abstractly equal value. (Reflexivity, symmetry and
transitivity are not needed for this step.) -/
theorem congruence_extends_to_terms {S : Signature} {V α : Type} (r : α → α → Prop)
    (I : (o : S.Op) → (Fin (S.arity o) → α) → α) (hc : Compatible r I)
    (ρ σ : V → α) (h : ∀ v, r (ρ v) (σ v)) (t : Term S V) :
    r (t.eval I ρ) (t.eval I σ) := by
  induction t with
  | var v => exact h v
  | app o ts ih => exact hc o _ _ (fun i => ih i)

/-- §1.2: if `r` is compatible with every function and two different objects are abstractly
equal, then all objects are abstractly equal: every distinction is erased. -/
theorem collapse_if_all_functions {α : Type} (r : α → α → Prop)
    (hall : ∀ (f : α → α) (x y : α), r x y → r (f x) (f y))
    {x y : α} (hne : x ≠ y) (hxy : r x y) (u v : α) : r u v := by
  classical
  have h := hall (fun z => if z = x then u else v) x y hxy
  simpa [hne.symm] using h

/-- §1.3: `X ≐ Y` exactly when the classes are equal. -/
theorem quotient_eq_iff {α : Type} (s : Setoid α) (x y : α) :
    (Quotient.mk s x = Quotient.mk s y) ↔ s.r x y :=
  Quotient.eq

/-- §1.3: an operation compatible with `≐` is well defined on classes. -/
theorem quotient_op_well_defined {α : Type} (s : Setoid α) (f : α → α → α)
    (hf : ∀ a a' b b', s.r a a' → s.r b b' → s.r (f a b) (f a' b')) :
    ∃ g : Quotient s → Quotient s → Quotient s,
      ∀ x y, g (Quotient.mk s x) (Quotient.mk s y) = Quotient.mk s (f x y) :=
  ⟨Quotient.map₂ f (fun _ _ h₁ _ _ h₂ => hf _ _ _ _ h₁ h₂), fun _ _ => rfl⟩

/-- §1.3: when each class contains one element, abstract equality is strict equality. -/
theorem strict_eq_iff_singleton_classes {α : Type} (r : α → α → Prop)
    (hrefl : ∀ x, r x x) (hsingle : ∀ x y, r x y → x = y) (x y : α) : r x y ↔ x = y :=
  ⟨hsingle x y, fun h => h ▸ hrefl x⟩

/-- The relation of the example of §1.3: `X - Y` is a multiple of 5. -/
def Mod5 (x y : ℤ) : Prop := (5 : ℤ) ∣ x - y

/-- §1.3, the example: on the integers, "`X - Y` is a multiple of 5" is reflexive, symmetric,
transitive and compatible with addition and multiplication; and `2 ≐ 7`. -/
theorem mod5_congruence_add_mul :
    (∀ x, Mod5 x x) ∧ (∀ x y, Mod5 x y → Mod5 y x) ∧
    (∀ x y z, Mod5 x y → Mod5 y z → Mod5 x z) ∧
    (∀ x x' y y', Mod5 x x' → Mod5 y y' → Mod5 (x + y) (x' + y')) ∧
    (∀ x x' y y', Mod5 x x' → Mod5 y y' → Mod5 (x * y) (x' * y')) ∧ Mod5 2 7 := by
  refine ⟨fun x => ⟨0, by ring⟩, ?_, ?_, ?_, ?_, ⟨-1, by norm_num⟩⟩
  · rintro x y ⟨a, ha⟩
    exact ⟨-a, by linarith⟩
  · rintro x y z ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by linarith⟩
  · rintro x x' y y' ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by linarith⟩
  · rintro x x' y y' ⟨a, ha⟩ ⟨b, hb⟩
    -- the identity of the supplement: xy - x'y' = (x - x')y + x'(y - y')
    exact ⟨a * y + x' * b, by
      have : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
      rw [this, ha, hb]; ring⟩

end

end AbstractPhysics.AbstractStructure.Equality
