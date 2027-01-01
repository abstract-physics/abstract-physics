import Mathlib

/-!
# Discrimination

Node of the theory: `AbstractStructure.DiscreteAndContinuous`.
-/

namespace AbstractPhysics.AbstractStructure.DiscreteAndContinuous

section

set_option linter.style.header false

universe u v w

variable {X : Type u} {ι : Type v} {β : Type w}

/-- Two candidates are equivalent for a family of tests when every test reads the same on both
(DC I.2). -/
def TestEquiv (f : ι → X → β) (x y : X) : Prop := ∀ i, f i x = f i y

theorem testEquiv_equivalence (f : ι → X → β) : Equivalence (TestEquiv f) :=
  ⟨fun _ _ => rfl, fun h i => (h i).symm, fun h₁ h₂ i => (h₁ i).trans (h₂ i)⟩

/-- The record of a candidate under a family of tests. -/
def record (f : ι → X → β) (x : X) : ι → β := fun i => f i x

/-- Deleting coordinates: the map from the records of a family to those of a subfamily. -/
def restrict {κ : Type*} (g : κ → ι) (r : ι → β) : κ → β := fun k => r (g k)

/-- DC (1): restriction of a common record, and compatibility of two successive restrictions. -/
theorem restriction_compatible {κ μ : Type*} (f : ι → X → β) (g : κ → ι) (h : μ → κ) :
    (∀ x, restrict g (record f x) = record (fun k => f (g k)) x) ∧
    (∀ r : ι → β, restrict h (restrict g r) = restrict (g ∘ h) r) ∧
    (∀ x y, TestEquiv f x y → TestEquiv (fun k => f (g k)) x y) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ hxy k => hxy (g k)⟩

end

end AbstractPhysics.AbstractStructure.DiscreteAndContinuous

namespace AbstractPhysics.AbstractStructure.DiscreteAndContinuous

section

set_option linter.style.header false

universe u v w

variable {X : Type u} {A : Type v} {ι : Type w} {β : Type*}

/-- A finite word of actions applied to a candidate; the first letter acts first. -/
def run (act : A → X → X) : List A → X → X
  | [], x => x
  | a :: w, x => run act w (act a x)

theorem run_append (act : A → X → X) (u w : List A) (x : X) :
    run act (u ++ w) x = run act w (run act u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih => exact ih (act a x)

/-- DC (2): agreement of all initial tests after every finite composite of actions. -/
def ContEquiv (act : A → X → X) (f : ι → X → β) (x y : X) : Prop :=
  ∀ i, ∀ w : List A, f i (run act w x) = f i (run act w y)

theorem contEquiv_equivalence (act : A → X → X) (f : ι → X → β) :
    Equivalence (ContEquiv act f) :=
  ⟨fun _ _ _ => rfl, fun h i w => (h i w).symm, fun h₁ h₂ i w => (h₁ i w).trans (h₂ i w)⟩

/-- DC I.3: the continuation equivalence keeps the initial tests, is preserved by every action,
and contains every relation with these two properties (in particular every such equivalence): it
is the coarsest. -/
theorem continuation_equivalence_coarsest (act : A → X → X) (f : ι → X → β) :
    (∀ x y, ContEquiv act f x y → TestEquiv f x y) ∧
    (∀ x y a, ContEquiv act f x y → ContEquiv act f (act a x) (act a y)) ∧
    (∀ r : X → X → Prop, (∀ x y, r x y → TestEquiv f x y) →
      (∀ x y a, r x y → r (act a x) (act a y)) → ∀ x y, r x y → ContEquiv act f x y) := by
  refine ⟨fun x y h i => h i [], fun x y a h i w => h i (a :: w), ?_⟩
  intro r hr hstep x y hxy i w
  induction w generalizing x y with
  | nil => exact hr x y hxy i
  | cons a w ih => exact ih (act a x) (act a y) (hstep x y a hxy)

/-- Agreement of all tests after every word of length less than `n`: the two candidates are
not separated at depth below `n`. -/
def AgreeBelow (act : A → X → X) (f : ι → X → β) (n : ℕ) (x y : X) : Prop :=
  ∀ i, ∀ w : List A, w.length < n → f i (run act w x) = f i (run act w y)

/-- DC (3) in the form of levels: if `x, y` agree below `m` and `y, z` agree below `n`, then
`x, z` agree below `min m n`; hence the depth of separation of `x, z` is at least the smaller of
the two others. -/
theorem depth_ultrametric (act : A → X → X) (f : ι → X → β) (m n : ℕ) (x y z : X)
    (h₁ : AgreeBelow act f m x y) (h₂ : AgreeBelow act f n y z) :
    AgreeBelow act f (min m n) x z := by
  intro i w hw
  exact (h₁ i w (lt_of_lt_of_le hw (min_le_left m n))).trans
    (h₂ i w (lt_of_lt_of_le hw (min_le_right m n)))

/-- DC (4): after a word `u` of length `m` the depth of separation drops by at most `m`. -/
theorem depth_shift_bound (act : A → X → X) (f : ι → X → β) (n : ℕ) (u : List A) (x y : X)
    (h : AgreeBelow act f n x y) :
    AgreeBelow act f (n - u.length) (run act u x) (run act u y) := by
  intro i w hw
  rw [← run_append, ← run_append]
  apply h i (u ++ w)
  rw [List.length_append]
  omega

end

end AbstractPhysics.AbstractStructure.DiscreteAndContinuous

namespace AbstractPhysics.AbstractStructure.DiscreteAndContinuous

section

set_option linter.style.header false

universe u v w

/-- DC, counterexample 1: on two points the identity and the constant map differ, agree at one
point; `x + x² = 0` holds over the two-element field; and no
quotient of the carrier maps onto a non-degenerate interval. -/
theorem counterexample_two_points :
    (id : Bool → Bool) ≠ (fun _ => false) ∧ (id false = (fun _ : Bool => false) false) ∧
    (∀ x : ZMod 2, x + x ^ 2 = 0) ∧
    ¬ ∃ g : Bool → Set.Icc (0 : ℝ) 1, Function.Surjective g := by
  refine ⟨?_, rfl, by decide, ?_⟩
  · intro h
    have := congrFun h true
    simp at this
  · rintro ⟨g, hg⟩
    have hfin : Finite (Set.Icc (0 : ℝ) 1) := Finite.of_surjective g hg
    have hinf : (Set.Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite zero_lt_one
    exact hinf (Set.toFinite _)

/-- DC, counterexample 1, closure: the identity and the constant map on two points are closed
under composition. -/
theorem two_point_actions_closed :
    (id ∘ (fun _ : Bool => false) = fun _ => false) ∧
    ((fun _ : Bool => false) ∘ (id : Bool → Bool) = fun _ => false) ∧
    ((fun _ : Bool => false) ∘ (fun _ : Bool => false) = fun _ => false) ∧
    ((id : Bool → Bool) ∘ id = id) :=
  ⟨rfl, rfl, rfl, rfl⟩

end

end AbstractPhysics.AbstractStructure.DiscreteAndContinuous
