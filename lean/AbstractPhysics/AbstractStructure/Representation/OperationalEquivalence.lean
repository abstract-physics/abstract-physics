import Mathlib
import AbstractPhysics.AbstractStructure.DiscreteAndContinuous.Discrimination

/-!
# Operational equivalence

Node of the theory: `AbstractStructure.Representation`.
-/

namespace AbstractPhysics.AbstractStructure.Representation

open AbstractPhysics.AbstractStructure.DiscreteAndContinuous

section

set_option linter.style.header false

universe u v w

variable {D : Type u} {C : Type v} {A : Type w} {ι : Type*} {β : Type*}

/-- DC (23): the complete record of a state, all tests after all words. -/
def fullRecord (act : A → D → D) (f : ι → D → β) (x : D) : ι × List A → β :=
  fun q => f q.1 (run act q.2 x)

/-- Equal complete records are the continuation equivalence of DC (2). -/
theorem fullRecord_eq_iff (act : A → D → D) (f : ι → D → β) (x y : D) :
    fullRecord act f x = fullRecord act f y ↔ ContEquiv act f x y := by
  constructor
  · intro h i w
    exact congrFun h (i, w)
  · intro h
    funext q
    exact h q.1 q.2

/-- A full equivalence of two models for the given tests and all continuations: a correspondence
that reaches every state of both, preserves the readings and is preserved by the actions. -/
def FullEquivalence (actD : A → D → D) (fD : ι → D → β) (actC : A → C → C) (fC : ι → C → β) : Prop :=
  ∃ ρ : D → C → Prop, (∀ x, ∃ y, ρ x y) ∧ (∀ y, ∃ x, ρ x y) ∧
    (∀ x y, ρ x y → ∀ i, fD i x = fC i y) ∧ (∀ x y a, ρ x y → ρ (actD a x) (actC a y))

/-- A correspondence that preserves readings and is preserved by actions matches complete
records. -/
theorem correspondence_matches_records (actD : A → D → D) (fD : ι → D → β) (actC : A → C → C)
    (fC : ι → C → β) (ρ : D → C → Prop) (hf : ∀ x y, ρ x y → ∀ i, fD i x = fC i y)
    (ha : ∀ x y a, ρ x y → ρ (actD a x) (actC a y)) (x : D) (y : C) (h : ρ x y) :
    fullRecord actD fD x = fullRecord actC fC y := by
  funext q
  obtain ⟨i, w⟩ := q
  show fD i (run actD w x) = fC i (run actC w y)
  induction w generalizing x y with
  | nil => exact hf x y h i
  | cons a w ih => exact ih (actD a x) (actC a y) (ha x y a h)

/-- Such a correspondence is one-to-one on the operational classes, in both directions: it is a
bijection of the quotients. -/
theorem correspondence_bijective_on_classes (actD : A → D → D) (fD : ι → D → β)
    (actC : A → C → C) (fC : ι → C → β) (ρ : D → C → Prop)
    (hf : ∀ x y, ρ x y → ∀ i, fD i x = fC i y)
    (ha : ∀ x y a, ρ x y → ρ (actD a x) (actC a y)) :
    (∀ x x' y, ρ x y → ρ x' y → ContEquiv actD fD x x') ∧
    (∀ x y y', ρ x y → ρ x y' → ContEquiv actC fC y y') ∧
    (∀ x x' y y', ρ x y → ρ x' y' → (ContEquiv actD fD x x' ↔ ContEquiv actC fC y y')) := by
  have m := correspondence_matches_records actD fD actC fC ρ hf ha
  refine ⟨fun x x' y h h' => ?_, fun x y y' h h' => ?_, fun x x' y y' h h' => ?_⟩
  · rw [← fullRecord_eq_iff, m x y h, m x' y h']
  · rw [← fullRecord_eq_iff, ← m x y h, ← m x y' h']
  · rw [← fullRecord_eq_iff, ← fullRecord_eq_iff, m x y h, m x' y' h']

/-- DC VII.1, the theorem: the two models are fully equivalent for the tests and all
continuations exactly when they realize the same set of complete records. -/
theorem equal_record_images_iff_equivalence (actD : A → D → D) (fD : ι → D → β)
    (actC : A → C → C) (fC : ι → C → β) :
    FullEquivalence actD fD actC fC ↔
      Set.range (fullRecord actD fD) = Set.range (fullRecord actC fC) := by
  constructor
  · rintro ⟨ρ, hl, hr, hf, ha⟩
    have m := correspondence_matches_records actD fD actC fC ρ hf ha
    apply Set.eq_of_subset_of_subset
    · rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := hl x
      exact ⟨y, (m x y hy).symm⟩
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := hr y
      exact ⟨x, m x y hx⟩
  · intro h
    refine ⟨fun x y => fullRecord actD fD x = fullRecord actC fC y, ?_, ?_, ?_, ?_⟩
    · intro x
      have : fullRecord actD fD x ∈ Set.range (fullRecord actC fC) := h ▸ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := this
      exact ⟨y, hy.symm⟩
    · intro y
      have : fullRecord actC fC y ∈ Set.range (fullRecord actD fD) := h ▸ ⟨y, rfl⟩
      obtain ⟨x, hx⟩ := this
      exact ⟨x, hx⟩
    · intro x y hxy i
      exact congrFun hxy (i, [])
    · intro x y a hxy
      funext q
      exact congrFun hxy (q.1, a :: q.2)

/-- The operational quotient of a model: its states up to the continuation equivalence. -/
def opSetoid (act : A → D → D) (f : ι → D → β) : Setoid D :=
  ⟨ContEquiv act f, contEquiv_equivalence act f⟩

/-- The definition of full equivalence used in this module is the same as a bijection of the
operational quotients that keeps every reading and intertwines every action (in both
directions of the equivalence of the two forms). -/
theorem fullEquivalence_iff_quotient_bijection (actD : A → D → D) (fD : ι → D → β)
    (actC : A → C → C) (fC : ι → C → β) :
    FullEquivalence actD fD actC fC ↔
      ∃ e : Quotient (opSetoid actD fD) ≃ Quotient (opSetoid actC fC),
        ∀ x y, e (Quotient.mk _ x) = Quotient.mk _ y →
          (∀ i, fD i x = fC i y) ∧ ∀ a, e (Quotient.mk _ (actD a x)) = Quotient.mk _ (actC a y) := by
  constructor
  · rintro ⟨ρ, hl, hr, hf, ha⟩
    obtain ⟨c1, c2, c3⟩ := correspondence_bijective_on_classes actD fD actC fC ρ hf ha
    choose φ hφ using hl
    choose ψ hψ using hr
    let e : Quotient (opSetoid actD fD) ≃ Quotient (opSetoid actC fC) :=
      { toFun := Quotient.map φ (fun x x' h => (c3 x x' (φ x) (φ x') (hφ x) (hφ x')).mp h)
        invFun := Quotient.map ψ (fun y y' h => (c3 (ψ y) (ψ y') y y' (hψ y) (hψ y')).mpr h)
        left_inv := by
          intro q
          induction q using Quotient.inductionOn with
          | _ x =>
            apply Quotient.sound
            exact c1 (ψ (φ x)) x (φ x) (hψ (φ x)) (hφ x)
        right_inv := by
          intro q
          induction q using Quotient.inductionOn with
          | _ y =>
            apply Quotient.sound
            exact c2 (ψ y) (φ (ψ y)) y (hφ (ψ y)) (hψ y) }
    refine ⟨e, fun x y hxy => ?_⟩
    have hy : ContEquiv actC fC (φ x) y := Quotient.exact hxy
    constructor
    · intro i
      rw [hf x (φ x) (hφ x) i]
      exact hy i []
    · intro a
      apply Quotient.sound
      have h1 : ContEquiv actC fC (φ (actD a x)) (actC a (φ x)) :=
        c2 (actD a x) _ _ (hφ (actD a x)) (ha x (φ x) a (hφ x))
      have h2 : ContEquiv actC fC (actC a (φ x)) (actC a y) :=
        (continuation_equivalence_coarsest actC fC).2.1 _ _ a hy
      exact (contEquiv_equivalence actC fC).trans h1 h2
  · rintro ⟨e, he⟩
    refine ⟨fun x y => e (Quotient.mk _ x) = Quotient.mk _ y, ?_, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨y, hy⟩ := Quotient.exists_rep (e (Quotient.mk _ x))
      exact ⟨y, hy.symm⟩
    · intro y
      obtain ⟨x, hx⟩ := Quotient.exists_rep (e.symm (Quotient.mk _ y))
      refine ⟨x, ?_⟩
      show e (Quotient.mk _ x) = Quotient.mk _ y
      rw [hx, Equiv.apply_symm_apply]
    · intro x y h
      exact (he x y h).1
    · intro x y a h
      exact (he x y h).2 a

/-- DC (23a), uniqueness: the map `T` with `P_c = T P_d` is unique when `P_d` is onto. -/
theorem factor_unique {X D' C' : Type*} (Pd : X → D') (Pc : X → C')
    (hd : Function.Surjective Pd) (T T' : D' → C') (hT : ∀ x, Pc x = T (Pd x))
    (hT' : ∀ x, Pc x = T' (Pd x)) : T = T' := by
  funext d
  obtain ⟨x, rfl⟩ := hd d
  rw [← hT, ← hT']

end

end AbstractPhysics.AbstractStructure.Representation

namespace AbstractPhysics.AbstractStructure.Representation

open AbstractPhysics.AbstractStructure.DiscreteAndContinuous

section

set_option linter.style.header false

universe u v w

/-- DC (23a): for two readouts onto their images, a bijection `T` with `P_c = T P_d` exists
exactly when the two readouts have the same fibres. -/
theorem bijective_factor_iff_fibers {X D C : Type*} (Pd : X → D) (Pc : X → C)
    (hd : Function.Surjective Pd) (hc : Function.Surjective Pc) :
    (∃ T : D ≃ C, ∀ x, Pc x = T (Pd x)) ↔ ∀ x y, Pd x = Pd y ↔ Pc x = Pc y := by
  constructor
  · rintro ⟨T, hT⟩ x y
    rw [hT x, hT y]
    exact T.injective.eq_iff.symm
  · intro h
    classical
    let T : D → C := fun d => Pc (Function.surjInv hd d)
    have hT : ∀ x, Pc x = T (Pd x) := fun x =>
      ((h _ _).mp (Function.surjInv_eq hd (Pd x))).symm
    have inj : Function.Injective T := by
      intro d d' hdd
      obtain ⟨x, rfl⟩ := hd d
      obtain ⟨x', rfl⟩ := hd d'
      rw [← hT x, ← hT x'] at hdd
      exact (h x x').mpr hdd
    have surj : Function.Surjective T := by
      intro c
      obtain ⟨x, rfl⟩ := hc c
      exact ⟨Pd x, (hT x).symm⟩
    exact ⟨Equiv.ofBijective T ⟨inj, surj⟩, hT⟩

/-- DC (24): if an evolution of the common family induces evolutions of both readouts, the map
`T` between the readouts intertwines them. -/
theorem conjugacy_of_common_classes {X D C : Type*} (Pd : X → D) (Pc : X → C) (T : D → C)
    (hT : ∀ x, Pc x = T (Pd x)) (hd : Function.Surjective Pd) (U : X → X) (Ud : D → D)
    (Uc : C → C) (hUd : ∀ x, Ud (Pd x) = Pd (U x)) (hUc : ∀ x, Uc (Pc x) = Pc (U x)) :
    ∀ d, T (Ud d) = Uc (T d) := by
  intro d
  obtain ⟨x, rfl⟩ := hd d
  rw [hUd, ← hT, ← hT, hUc]

/-- DC VII.2, last sentence: if the reconstruction of a reading is equivalent to the state and
the second readout respects that equivalence, then `P_c R_d P_d = P_c`. -/
theorem reconstruction_identity {X D C : Type*} (Pd : X → D) (Pc : X → C) (Rd : D → X)
    (E : X → X → Prop) (hR : ∀ x, E (Rd (Pd x)) x) (hPc : ∀ x y, E x y → Pc x = Pc y) (x : X) :
    Pc (Rd (Pd x)) = Pc x :=
  hPc _ _ (hR x)

end

end AbstractPhysics.AbstractStructure.Representation
