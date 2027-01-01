import AbstractPhysics.AbstractStructure.Action.ActionsAndInstances
import AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration
import Mathlib.Data.Set.Image

/-!
# Realization

Node of the theory: `AbstractStructure.Representation`.
-/

namespace AbstractPhysics.AbstractStructure.Action.Action

open AbstractPhysics.AbstractStructure.Action AbstractPhysics.AbstractStructure.CoreForms

section

variable {S M N S' M' N' S'' M'' N'' : Type*}

/-- M2-T008. A map of structures: maps on actions, objects and outcomes carrying every defined
outcome to a defined outcome. -/
structure Hom (α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N) (β : _root_.AbstractPhysics.AbstractStructure.Action.Action S' M' N') where
  fS : S → S'
  fM : M → M'
  fN : N → N'
  map : ∀ T G n, n ∈ α.c T G → fN n ∈ β.c (fS T) (fM G)

end

end AbstractPhysics.AbstractStructure.Action.Action

namespace AbstractPhysics.AbstractStructure.Action.Action.Hom

open AbstractPhysics.AbstractStructure.Action AbstractPhysics.AbstractStructure.CoreForms

section

variable {S M N S' M' N' S'' M'' N'' : Type*}

/-- The identity map. -/
def id (α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N) : Hom α α := ⟨fun T => T, fun G => G, fun n => n, fun _ _ _ h => h⟩

/-- Composition of maps of structures. -/
def comp {α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N} {β : _root_.AbstractPhysics.AbstractStructure.Action.Action S' M' N'} {γ : _root_.AbstractPhysics.AbstractStructure.Action.Action S'' M'' N''} (g : Hom β γ)
    (f : Hom α β) : Hom α γ :=
  ⟨g.fS ∘ f.fS, g.fM ∘ f.fM, g.fN ∘ f.fN, fun T G n h => g.map _ _ _ (f.map T G n h)⟩

end

end AbstractPhysics.AbstractStructure.Action.Action.Hom

namespace AbstractPhysics.AbstractStructure.Action.Action.Hom

open AbstractPhysics.AbstractStructure.Action AbstractPhysics.AbstractStructure.CoreForms

section

variable {S M N S' M' N' S'' M'' N'' : Type*}

variable {α : Action S M N} {β : Action S' M' N'} (f : Hom α β)

/-- M2-T008. A map carries agreement to agreement. -/
theorem agree {A B : S} {G : M} (h : α.Agree A B G) : β.Agree (f.fS A) (f.fS B) (f.fM G) := by
  obtain ⟨n, hA, hB⟩ := h
  exact ⟨f.fN n, f.map A G n hA, f.map B G n hB⟩

/-- M2-T008. A map carries an instance to an instance if it keeps the two actions distinct. -/
theorem isInstance {A B : S} {G : M} (h : α.IsInstance A B G) (hne : f.fS A ≠ f.fS B) :
    β.IsInstance (f.fS A) (f.fS B) (f.fM G) := by
  obtain ⟨n, hA, hB, _⟩ := h
  exact ⟨f.fN n, f.map A G n hA, f.map B G n hB, hne⟩

/-- M2-T008. The image of the equalizer lies in the equalizer of the images. -/
theorem image_equalizer (A B : S) :
    f.fM '' α.equalizer A B ⊆ β.equalizer (f.fS A) (f.fS B) := by
  rintro _ ⟨G, hG, rfl⟩
  exact f.agree hG

/-- M2-T008. An equivalence on a class is carried to an equivalence on the image of the class,
if the two actions stay distinct. -/
theorem equivOn {A B : S} {K : Set M} (h : α.EquivOn A B K) (hne : f.fS A ≠ f.fS B) :
    β.EquivOn (f.fS A) (f.fS B) (f.fM '' K) := by
  refine ⟨hne, ?_⟩
  rintro _ ⟨G, hG, rfl⟩
  exact f.agree (h.2 G hG)

/-- M2-T008. A map that is injective on outcomes and reflects definedness reflects
agreement. -/
theorem agree_reflect (hN : Function.Injective f.fN)
    (hdom : ∀ T G, (β.c (f.fS T) (f.fM G)).Dom → (α.c T G).Dom) {A B : S} {G : M}
    (h : β.Agree (f.fS A) (f.fS B) (f.fM G)) : α.Agree A B G := by
  obtain ⟨m, hA, hB⟩ := h
  have dA := hdom A G (Part.dom_iff_mem.2 ⟨m, hA⟩)
  have dB := hdom B G (Part.dom_iff_mem.2 ⟨m, hB⟩)
  have eA : f.fN ((α.c A G).get dA) = m := Part.mem_unique (f.map A G _ (Part.get_mem dA)) hA
  have eB : f.fN ((α.c B G).get dB) = m := Part.mem_unique (f.map B G _ (Part.get_mem dB)) hB
  have e : (α.c A G).get dA = (α.c B G).get dB := hN (eA.trans eB.symm)
  exact ⟨(α.c A G).get dA, Part.get_mem dA, e ▸ Part.get_mem dB⟩

/-- M2-T008. For a faithful realization (injective on actions and on outcomes, reflecting
definedness) the instances of the two structures correspond exactly. -/
theorem isInstance_iff (hS : Function.Injective f.fS) (hN : Function.Injective f.fN)
    (hdom : ∀ T G, (β.c (f.fS T) (f.fM G)).Dom → (α.c T G).Dom) (A B : S) (G : M) :
    α.IsInstance A B G ↔ β.IsInstance (f.fS A) (f.fS B) (f.fM G) := by
  constructor
  · intro h
    exact f.isInstance h fun e => ((_root_.AbstractPhysics.AbstractStructure.Action.Action.isInstance_iff α A B G).1 h).1 (hS e)
  · intro h
    rw [_root_.AbstractPhysics.AbstractStructure.Action.Action.isInstance_iff] at h ⊢
    exact ⟨fun e => h.1 (congrArg f.fS e), f.agree_reflect hN hdom h.2⟩

end

end AbstractPhysics.AbstractStructure.Action.Action.Hom

namespace AbstractPhysics.AbstractStructure.Action.Action

open AbstractPhysics.AbstractStructure.Action AbstractPhysics.AbstractStructure.CoreForms

section

variable {S M N S' M' N' S'' M'' N'' : Type*}

/-- M2-T009. The product of two structures: componentwise. -/
def prod (α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N) (β : _root_.AbstractPhysics.AbstractStructure.Action.Action S' M' N') : _root_.AbstractPhysics.AbstractStructure.Action.Action (S × S') (M × M') (N × N') :=
  ⟨fun T G => (α.c T.1 G.1).bind fun n => (β.c T.2 G.2).map fun n' => (n, n')⟩

theorem prod_agree {α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N} {β : _root_.AbstractPhysics.AbstractStructure.Action.Action S' M' N'} {A B : S} {A' B' : S'} {G : M}
    {G' : M'} (h : α.Agree A B G) (h' : β.Agree A' B' G') :
    (α.prod β).Agree (A, A') (B, B') (G, G') := by
  obtain ⟨n, hA, hB⟩ := h
  obtain ⟨n', hA', hB'⟩ := h'
  refine ⟨(n, n'), ?_, ?_⟩
  · exact Part.mem_bind hA (Part.mem_map _ hA')
  · exact Part.mem_bind hB (Part.mem_map _ hB')

/-- M2-T009. An instance in one factor together with agreement in the other is an instance of
the product. -/
theorem prod_isInstance {α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N} {β : _root_.AbstractPhysics.AbstractStructure.Action.Action S' M' N'} {A B : S} {A' B' : S'} {G : M}
    {G' : M'} (h : α.IsInstance A B G) (h' : β.Agree A' B' G') :
    (α.prod β).IsInstance (A, A') (B, B') (G, G') := by
  rw [_root_.AbstractPhysics.AbstractStructure.Action.Action.isInstance_iff] at h ⊢
  exact ⟨fun e => h.1 (congrArg Prod.fst e), prod_agree h.2 h'⟩

end

end AbstractPhysics.AbstractStructure.Action.Action

namespace AbstractPhysics.AbstractStructure.Representation

open AbstractPhysics.AbstractStructure.Action AbstractPhysics.AbstractStructure.CoreForms

section

variable {S M N N' : Type*}

/-- M2-T009. Observation creates instances: for a total action `f` and a map `o` of the
outcomes, `(A, B, G)` is an instance of the observed action exactly when `A ≠ B` and `o`
identifies the two outcomes. -/
theorem observation_instance (f : S → M → N) (o : N → N') (A B : S) (G : M) :
    (Action.ofTotal fun T G => o (f T G)).IsInstance A B G ↔ A ≠ B ∧ o (f A G) = o (f B G) := by
  rw [Action.isInstance_iff, Action.equalizer, Set.mem_setOf_eq, Action.ofTotal_agree]

/-- M2-T009. Two distinct actions with the same effect on every object form an instance at
every object. -/
theorem instance_of_ext_eq (f : S → M → N) (A B : S) (hne : A ≠ B) (h : f A = f B) (G : M) :
    (Action.ofTotal f).IsInstance A B G := by
  rw [Action.isInstance_iff]
  exact ⟨hne, (Action.ofTotal_agree f A B G).2 (by rw [h])⟩

/-- M2-T009. The instances between actions of different effect are those of the faithful
structure of effects: `(A, B, G)` with `f A ≠ f B` is an instance iff the effects `f A`, `f B`,
as distinct maps, agree at `G`. -/
theorem extensional_instance (f : S → M → N) (A B : S) (G : M) (hAB : f A ≠ f B) :
    (Action.ofTotal f).IsInstance A B G
      ↔ (Action.ofTotal fun (e : M → N) (G : M) => e G).IsInstance (f A) (f B) G := by
  rw [Action.isInstance_iff, Action.isInstance_iff, Action.equalizer, Action.equalizer,
    Set.mem_setOf_eq, Set.mem_setOf_eq, Action.ofTotal_agree, Action.ofTotal_agree]
  exact ⟨fun h => ⟨hAB, h.2⟩, fun h => ⟨fun e => hAB (by rw [e]), h.2⟩⟩

end

end AbstractPhysics.AbstractStructure.Representation

namespace AbstractPhysics.AbstractStructure.Representation

open AbstractPhysics.AbstractStructure.Action AbstractPhysics.AbstractStructure.CoreForms

section

variable {k A B V V' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- M2-T010. A map of the data of the second principle: a homomorphism `h` of algebras and a
linear map `ψ` of the values that intertwine the two pairs of maps. The _root_.AbstractPhysics.AbstractStructure.CoreForms.residual is carried to
the _root_.AbstractPhysics.AbstractStructure.CoreForms.residual. -/
theorem residual_map (h : A →ₐ[k] B) (ψ : V →ₗ[k] V') (L R : A →ₗ[k] V) (L' R' : B →ₗ[k] V')
    (hL : ∀ a, ψ (L a) = L' (h a)) (hR : ∀ a, ψ (R a) = R' (h a)) (K : V) (X : A) :
    _root_.AbstractPhysics.AbstractStructure.CoreForms.residual L' R' (ψ K) (h X) = ψ (_root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X) := by
  unfold _root_.AbstractPhysics.AbstractStructure.CoreForms.residual
  rw [map_sub, map_add, hL, hR, _root_.map_mul h]

/-- M2-T010. Hence a solution is carried to a solution. -/
theorem solution_map (h : A →ₐ[k] B) (ψ : V →ₗ[k] V') (L R : A →ₗ[k] V) (L' R' : B →ₗ[k] V')
    (hL : ∀ a, ψ (L a) = L' (h a)) (hR : ∀ a, ψ (R a) = R' (h a)) (K : V) (X : A)
    (hX : _root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X = 0) : _root_.AbstractPhysics.AbstractStructure.CoreForms.residual L' R' (ψ K) (h X) = 0 := by
  rw [residual_map h ψ L R L' R' hL hR, hX, map_zero]

/-- M2-T010. If the map of the values is injective, solutions are reflected: the realization
is faithful for the second principle. -/
theorem solution_reflect (h : A →ₐ[k] B) (ψ : V →ₗ[k] V') (hψ : Function.Injective ψ)
    (L R : A →ₗ[k] V) (L' R' : B →ₗ[k] V')
    (hL : ∀ a, ψ (L a) = L' (h a)) (hR : ∀ a, ψ (R a) = R' (h a)) (K : V) (X : A)
    (hX : _root_.AbstractPhysics.AbstractStructure.CoreForms.residual L' R' (ψ K) (h X) = 0) : _root_.AbstractPhysics.AbstractStructure.CoreForms.residual L R K X = 0 := by
  rw [residual_map h ψ L R L' R' hL hR] at hX
  exact hψ (by rw [hX, map_zero])

end

end AbstractPhysics.AbstractStructure.Representation

namespace AbstractPhysics.AbstractStructure.Representation

open AbstractPhysics.AbstractStructure.Action AbstractPhysics.AbstractStructure.CoreForms

section

variable {S M N : Type*}

/-- M2-T011. The relation "no outcome on an object of the class distinguishes the two actions",
for a total action `f` and a class `K`: an equivalence relation on the actions. -/
def classSetoid (f : S → M → N) (K : Set M) : Setoid S where
  r A B := ∀ G ∈ K, f A G = f B G
  iseqv := ⟨fun _ _ _ => rfl, fun h G hG => (h G hG).symm,
    fun h h' G hG => (h G hG).trans (h' G hG)⟩

/-- M2-T011. The single structure that replaces the actions equivalent on `K`: the classes of
actions, acting on the objects of `K`. -/
def classAct (f : S → M → N) (K : Set M) : Quotient (classSetoid f K) → K → N :=
  Quotient.lift (fun A (G : K) => f A G.1) fun _ _ h => funext fun G => h G.1 G.2

/-- M2-T011. The original action on the class factors through the single structure. -/
theorem classAct_mk (f : S → M → N) (K : Set M) (A : S) (G : K) :
    classAct f K (Quotient.mk _ A) G = f A G.1 := rfl

/-- M2-T011. Two distinct actions are equivalent on `K` exactly when they are distinct and
have the same class. -/
theorem equivOn_iff_class (f : S → M → N) (K : Set M) (A B : S) :
    (Action.ofTotal f).EquivOn A B K
      ↔ A ≠ B ∧ (Quotient.mk (classSetoid f K) A = Quotient.mk (classSetoid f K) B) := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun G hG => (Action.ofTotal_agree f A B G).1 (h G hG)⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun G hG => (Action.ofTotal_agree f A B G).2 (h G hG)⟩

/-- M2-T011. The single structure is faithful on the class: two classes with the same outcome
on every object of `K` are equal. After the replacement no equivalence on the whole class
remains. -/
theorem classAct_injective (f : S → M → N) (K : Set M) :
    Function.Injective (classAct f K) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | _ A =>
    induction b using Quotient.inductionOn with
    | _ B =>
      apply Quotient.sound
      intro G hG
      exact congrFun h ⟨G, hG⟩

/-- M2-T011. What the assertion excludes: if `A`, `B` are equivalent on `K`, then for every
object of `K` and every observation `o` of the outcomes, `o(AG) = o(BG)`; in particular no
function of the object can be recovered from the difference of the two outcomes. -/
theorem equivOn_excludes {N' : Type*} (f : S → M → N) (K : Set M) (A B : S)
    (h : (Action.ofTotal f).EquivOn A B K) (o : N → N') (G : M) (hG : G ∈ K) :
    o (f A G) = o (f B G) := by
  rw [(Action.ofTotal_agree f A B G).1 (h.2 G hG)]

/-- M2-T011. A larger class has finer classes: if `K ⊆ K'`, equivalence on `K'` implies
equivalence on `K`; the assertion on the larger class is the stronger one. -/
theorem classSetoid_mono (f : S → M → N) {K K' : Set M} (hK : K ⊆ K') (A B : S)
    (h : (classSetoid f K').r A B) : (classSetoid f K).r A B := fun G hG => h G (hK hG)

end

end AbstractPhysics.AbstractStructure.Representation

namespace AbstractPhysics.AbstractStructure.Action

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Representation

section

variable {S M N : Type*}

/-- M2-T011, partial actions. The actions whose outcome is defined on every object of `K`. -/
def _root_.AbstractPhysics.AbstractStructure.Action.Action.definedOn (α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N) (K : Set M) : Set S := {A | ∀ G ∈ K, (α.c A G).Dom}

/-- M2-T011, partial actions. On the actions defined on `K`: the same outcome on every object
of `K`. -/
def _root_.AbstractPhysics.AbstractStructure.Action.Action.classSetoid (α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N) (K : Set M) : Setoid (α.definedOn K) where
  r A B := ∀ G ∈ K, α.c A.1 G = α.c B.1 G
  iseqv := ⟨fun _ _ _ => rfl, fun h G hG => (h G hG).symm,
    fun h h' G hG => (h G hG).trans (h' G hG)⟩

/-- M2-T011, partial actions. The single structure: the classes of actions defined on `K`,
acting on the objects of `K`, with outcomes that are always defined. -/
def _root_.AbstractPhysics.AbstractStructure.Action.Action.classAct (α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N) (K : Set M) :
    Quotient (α.classSetoid K) → K → N :=
  Quotient.lift (fun A (G : K) => (α.c A.1 G.1).get (A.2 G.1 G.2)) fun A B h =>
    funext fun G => by
      have e := h G.1 G.2
      exact Part.get_eq_get_of_eq _ _ e

/-- M2-T011, partial actions. The original action factors through the single structure. -/
theorem _root_.AbstractPhysics.AbstractStructure.Action.Action.classAct_mk (α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N) (K : Set M) (A : α.definedOn K) (G : K) :
    α.classAct K (Quotient.mk _ A) G ∈ α.c A.1 G.1 :=
  Part.get_mem _

/-- M2-T011, partial actions. For actions defined on `K`: they agree at an object of `K` (both
outcomes defined and equal) exactly when the two partial outcomes are equal. -/
theorem _root_.AbstractPhysics.AbstractStructure.Action.Action.agree_iff_eq_of_defined (α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N) (K : Set M) (A B : α.definedOn K)
    (G : M) (hG : G ∈ K) : α.Agree A.1 B.1 G ↔ α.c A.1 G = α.c B.1 G := by
  constructor
  · rintro ⟨n, hA, hB⟩
    rw [Part.eq_some_iff.2 hA, Part.eq_some_iff.2 hB]
  · intro h
    exact ⟨(α.c A.1 G).get (A.2 G hG), Part.get_mem _, h ▸ Part.get_mem _⟩

/-- M2-T011, partial actions. Two actions defined on `K` are equivalent on `K` exactly when they
are distinct and have the same class. -/
theorem _root_.AbstractPhysics.AbstractStructure.Action.Action.equivOn_iff_class (α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N) (K : Set M) (A B : α.definedOn K) :
    α.EquivOn A.1 B.1 K
      ↔ A.1 ≠ B.1 ∧ Quotient.mk (α.classSetoid K) A = Quotient.mk (α.classSetoid K) B := by
  rw [Quotient.eq]
  constructor
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun G hG => (α.agree_iff_eq_of_defined K A B G hG).1 (h G hG)⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, fun G hG => (α.agree_iff_eq_of_defined K A B G hG).2 (h G hG)⟩

/-- M2-T011, partial actions. The replacement is complete: two classes with the same outcome on
every object of `K` are equal. -/
theorem _root_.AbstractPhysics.AbstractStructure.Action.Action.classAct_injective (α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N) (K : Set M) :
    Function.Injective (α.classAct K) := by
  intro a b h
  induction a using Quotient.inductionOn with
  | _ A =>
    induction b using Quotient.inductionOn with
    | _ B =>
      apply Quotient.sound
      intro G hG
      have e := congrFun h ⟨G, hG⟩
      change (α.c A.1 G).get (A.2 G hG) = (α.c B.1 G).get (B.2 G hG) at e
      rw [← Part.some_get (A.2 G hG), ← Part.some_get (B.2 G hG), e]

/-- M2-T011, partial actions. An action equivalent on `K` to another is defined on `K`: the
equivalence of the first principle can hold only between actions defined on the whole class. -/
theorem _root_.AbstractPhysics.AbstractStructure.Action.Action.EquivOn.definedOn (α : _root_.AbstractPhysics.AbstractStructure.Action.Action S M N) {K : Set M} {A B : S}
    (h : α.EquivOn A B K) : A ∈ α.definedOn K ∧ B ∈ α.definedOn K := by
  refine ⟨fun G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨n, hA, _⟩ := h.2 G hG; exact Part.dom_iff_mem.2 ⟨n, hA⟩
  · obtain ⟨n, _, hB⟩ := h.2 G hG; exact Part.dom_iff_mem.2 ⟨n, hB⟩

end

end AbstractPhysics.AbstractStructure.Action
