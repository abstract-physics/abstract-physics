import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Part
import Mathlib.Tactic

/-!
# Actions and instances

Node of the theory: `AbstractStructure.Action`.
-/

namespace AbstractPhysics.AbstractStructure.Action

section

/-- M1-D001. A typed partial action: actions `S`, objects `M`, outcomes `N`,
and a partial map `c : S × M ⇀ N`. `c T G` is the outcome of `T` on `G` when defined. -/
structure Action (S M N : Type*) where
  c : S → M → Part N

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action.Action

open AbstractPhysics.AbstractStructure.Action

section

variable {S M N : Type*}

/-- M1-D001. `(A, B, G)` is an instance of the first principle: both outcomes are
defined, they are equal, and the actions are distinct. -/
def IsInstance (α : Action S M N) (A B : S) (G : M) : Prop :=
  ∃ n, n ∈ α.c A G ∧ n ∈ α.c B G ∧ A ≠ B

/-- The outcomes of `A` and `B` on `G` are both defined and equal. -/
def Agree (α : Action S M N) (A B : S) (G : M) : Prop :=
  ∃ n, n ∈ α.c A G ∧ n ∈ α.c B G

/-- M2-D001. The equalizer of two actions. -/
def equalizer (α : Action S M N) (A B : S) : Set M :=
  {G | α.Agree A B G}

/-- M1-D003. Two distinct actions are equivalent on a class `K` of objects. -/
def EquivOn (α : Action S M N) (A B : S) (K : Set M) : Prop :=
  A ≠ B ∧ ∀ G ∈ K, α.Agree A B G

/-- An instance is exactly: distinct actions, and the object lies in the equalizer. -/
theorem isInstance_iff (α : Action S M N) (A B : S) (G : M) :
    α.IsInstance A B G ↔ A ≠ B ∧ G ∈ α.equalizer A B := by
  constructor
  · rintro ⟨n, hA, hB, hne⟩
    exact ⟨hne, n, hA, hB⟩
  · rintro ⟨hne, n, hA, hB⟩
    exact ⟨n, hA, hB, hne⟩

/-- Remark to M2-D001. `A`, `B` are equivalent on `K` iff they are distinct and
`K` is contained in the equalizer: the equalizer is the largest class of equivalence. -/
theorem equivOn_iff_subset (α : Action S M N) (A B : S) (K : Set M) :
    α.EquivOn A B K ↔ A ≠ B ∧ K ⊆ α.equalizer A B := Iff.rfl

end

end AbstractPhysics.AbstractStructure.Action.Action

namespace AbstractPhysics.AbstractStructure.Action

section

variable {S M N : Type*}

/-- A total action `S → M → N` as a typed partial action that is everywhere defined. -/
def Action.ofTotal (f : S → M → N) : Action S M N := ⟨fun T G => Part.some (f T G)⟩

theorem Action.ofTotal_agree (f : S → M → N) (A B : S) (G : M) :
    (Action.ofTotal f).Agree A B G ↔ f A G = f B G := by
  constructor
  · rintro ⟨n, hA, hB⟩
    have h1 : n = f A G := by simpa [Action.ofTotal] using hA
    have h2 : n = f B G := by simpa [Action.ofTotal] using hB
    rw [← h1, ← h2]
  · intro h
    exact ⟨f A G, by simp [Action.ofTotal], by simp [Action.ofTotal, h]⟩

/-- M2-T001 (total case). There is an instance at `G` iff evaluation at `G`,
`T ↦ T G`, is not injective. -/
theorem exists_instance_iff_not_injective (f : S → M → N) (G : M) :
    (∃ A B, (Action.ofTotal f).IsInstance A B G) ↔ ¬ Function.Injective (fun T => f T G) := by
  constructor
  · rintro ⟨A, B, h⟩ hinj
    rw [Action.isInstance_iff] at h
    exact h.1 (hinj ((Action.ofTotal_agree f A B G).1 h.2))
  · intro h
    simp only [Function.Injective, not_forall] at h
    obtain ⟨A, B, hAB, hne⟩ := h
    exact ⟨A, B, (Action.isInstance_iff _ A B G).2 ⟨hne, (Action.ofTotal_agree f A B G).2 hAB⟩⟩

/-- M2-T001 (general, partial case). With `S_G` the actions defined on `G`:
an instance at `G` is a pair of distinct elements of `S_G` with the same value. -/
theorem Action.isInstance_iff_eval (α : Action S M N) (A B : S) (G : M) :
    α.IsInstance A B G ↔
      ∃ (hA : (α.c A G).Dom) (hB : (α.c B G).Dom), A ≠ B ∧ (α.c A G).get hA = (α.c B G).get hB := by
  constructor
  · rintro ⟨n, ⟨hA, rfl⟩, ⟨hB, h⟩, hne⟩
    exact ⟨hA, hB, hne, h.symm⟩
  · rintro ⟨hA, hB, hne, h⟩
    exact ⟨(α.c A G).get hA, Part.get_mem hA, h ▸ Part.get_mem hB, hne⟩

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

variable {S M N : Type*}

variable {k W W' : Type*} [Ring k] [AddCommGroup W] [AddCommGroup W'] [Module k W] [Module k W']

/-- M2-T002. For linear maps on a common space, the equalizer is the kernel of the difference. -/
theorem equalizer_linear (A B : W →ₗ[k] W') :
    (Action.ofTotal (fun (T : W →ₗ[k] W') (G : W) => T G)).equalizer A B
      = (LinearMap.ker (A - B) : Set W) := by
  ext G
  simp only [Action.equalizer, Set.mem_ofPred_eq, SetLike.mem_coe, LinearMap.mem_ker,
    LinearMap.sub_apply, sub_eq_zero]
  exact Action.ofTotal_agree _ A B G

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

variable {S M N : Type*}

variable {Mo : Type*} [Monoid Mo]

/-- M2-T003. In a monoid acting on itself, a right-cancellable `G` admits no instance. -/
theorem no_instance_of_right_cancel (G : Mo) (hG : ∀ T T' : Mo, T * G = T' * G → T = T')
    (A B : Mo) : ¬ (Action.ofTotal (fun T G : Mo => T * G)).IsInstance A B G := by
  intro h
  rw [Action.isInstance_iff] at h
  exact h.1 (hG A B ((Action.ofTotal_agree _ A B G).1 h.2))

/-- An element with a right inverse is right-cancellable. -/
theorem right_cancel_of_right_inverse (G G' : Mo) (h : G * G' = 1) (T T' : Mo)
    (hT : T * G = T' * G) : T = T' := by
  calc T = T * (G * G') := by rw [h, mul_one]
    _ = (T * G) * G' := by rw [mul_assoc]
    _ = (T' * G) * G' := by rw [hT]
    _ = T' * (G * G') := by rw [mul_assoc]
    _ = T' := by rw [h, mul_one]

/-- M2-T003, second assertion. No instance at an invertible `G`. -/
theorem no_instance_of_isUnit (G : Mo) (hG : IsUnit G) (A B : Mo) :
    ¬ (Action.ofTotal (fun T G : Mo => T * G)).IsInstance A B G := by
  obtain ⟨u, rfl⟩ := hG
  exact no_instance_of_right_cancel _
    (fun T T' => right_cancel_of_right_inverse (u : Mo) (↑u⁻¹ : Mo) (Units.mul_inv u) T T') A B

/-- M2-T004. If `G` has a left inverse `L` and also a right inverse, then every
`B` with `B * G = 1` equals `L`: the reading `A = G⁻¹` has no instance. -/
theorem left_inverse_unique_of_right_inverse (G L R B : Mo) (hL : L * G = 1) (hR : G * R = 1)
    (hB : B * G = 1) : B = L :=
  right_cancel_of_right_inverse G R hR B L (hB.trans hL.symm)

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

variable {S M N : Type*}

/-- M2-T005. `A ∘ G = B ∘ G` iff `A` and `B` agree on the image of `G`. -/
theorem comp_eq_iff_eqOn_range {U W W' : Type*} (G : U → W) (A B : W → W') :
    A ∘ G = B ∘ G ↔ Set.EqOn A B (Set.range G) := by
  constructor
  · rintro h _ ⟨u, rfl⟩
    exact congrFun h u
  · intro h
    funext u
    exact h ⟨u, rfl⟩

/-- M2-T005, second assertion. If `G` is surjective, `A ∘ G = B ∘ G` forces `A = B`. -/
theorem eq_of_comp_eq_of_surjective {U W W' : Type*} (G : U → W) (hG : Function.Surjective G)
    (A B : W → W') (h : A ∘ G = B ∘ G) : A = B := by
  funext w
  obtain ⟨u, rfl⟩ := hG w
  exact congrFun h u

/-- M2-X003. For a group acting on a set: `A • G = B • G` iff `B⁻¹ * A` fixes `G`. -/
theorem smul_eq_smul_iff_mem_stabilizer {Γ Ω : Type*} [Group Γ] [MulAction Γ Ω]
    (A B : Γ) (G : Ω) : A • G = B • G ↔ (B⁻¹ * A) • G = G := by
  rw [mul_smul, inv_smul_eq_iff]

/-- M2-X003, second assertion. There are distinct `A`, `B` with `A • G = B • G`
iff some non-trivial element fixes `G`. -/
theorem exists_distinct_agree_iff_stabilizer_nontrivial {Γ Ω : Type*} [Group Γ] [MulAction Γ Ω]
    (G : Ω) : (∃ A B : Γ, A ≠ B ∧ A • G = B • G) ↔ ∃ g : Γ, g ≠ 1 ∧ g • G = G := by
  constructor
  · rintro ⟨A, B, hne, h⟩
    refine ⟨B⁻¹ * A, ?_, (smul_eq_smul_iff_mem_stabilizer A B G).1 h⟩
    intro h1
    exact hne (by rw [inv_mul_eq_one] at h1; exact h1.symm)
  · rintro ⟨g, hg, hfix⟩
    exact ⟨g, 1, hg, by rw [one_smul, hfix]⟩

/-- M2-X001. In real 2×2 matrices: `G = diag(1,0)`, `A = I`, `B = diag(1,2)`;
then `A * G = B * G`, `A ≠ B`. -/
theorem matrix_witness :
    let G : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]
    A * G = B * G ∧ A ≠ B := by
  intro G A B
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [G, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 1) 1
    simp [A, B] at this

end

end AbstractPhysics.AbstractStructure.Action
