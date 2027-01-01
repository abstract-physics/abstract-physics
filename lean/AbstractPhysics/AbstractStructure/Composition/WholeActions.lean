import Mathlib

/-!
# Whole actions

Node of the theory: `AbstractStructure.Composition`.
-/

namespace AbstractPhysics.AbstractStructure.Composition

section

open Finset

/-- (P12, st. 2, the general content) An induced action sends a whole concentrated on one element to a
whole concentrated on one element: any type, any map, any weight. -/
theorem induced_keeps_concentration {α β : Type*} (f : α → β) (a : α) (c : ℝ) :
    (Finsupp.mapDomain f (Finsupp.single a c)).support.card ≤ 1 := by
  classical
  rw [Finsupp.mapDomain_single]
  exact (Finset.card_le_card Finsupp.support_single_subset).trans (by simp)

/-- (P12, st. 2, its limit) The same mixing on two elements IS induced by an action on elements
once the set of elements is enlarged by a second factor and the result is carried to the coarse set:
`f (a, r) = (a + r, r)` is a bijection of `Fin 2 × Fin 2`; the whole is concentrated on the first
element of the coarse set (weight `1/2` on each of `(0,0)`, `(0,1)`), and its image under `f`,
carried over by the projection, is "half on each". -/
theorem mixing_from_elements_of_a_larger_set :
    ∃ f : Fin 2 × Fin 2 → Fin 2 × Fin 2, Function.Bijective f ∧
      Finsupp.mapDomain Prod.fst
        (Finsupp.single ((0 : Fin 2), (0 : Fin 2)) (1 / 2 : ℝ) + Finsupp.single (0, 1) (1 / 2))
        = Finsupp.single 0 1 ∧
      Finsupp.mapDomain Prod.fst (Finsupp.mapDomain f
        (Finsupp.single ((0 : Fin 2), (0 : Fin 2)) (1 / 2 : ℝ) + Finsupp.single (0, 1) (1 / 2)))
        = Finsupp.single 0 (1 / 2) + Finsupp.single 1 (1 / 2) := by
  refine ⟨fun p => (p.1 + p.2, p.2), ?_, ?_, ?_⟩
  · decide
  · rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single, ← Finsupp.single_add]
    norm_num
  · simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rfl

end

end AbstractPhysics.AbstractStructure.Composition

namespace AbstractPhysics.AbstractStructure.Composition

section

open Finset

variable {α β γ : Type*}

theorem whole_action_comp (f : α → β) (g : β → γ) (w : α →₀ ℝ) :
    Finsupp.mapDomain (g ∘ f) w = Finsupp.mapDomain g (Finsupp.mapDomain f w) :=
  Finsupp.mapDomain_comp

theorem whole_action_id (w : α →₀ ℝ) : Finsupp.mapDomain id w = w := Finsupp.mapDomain_id

theorem whole_action_total (f : α → β) (w : α →₀ ℝ) :
    (Finsupp.mapDomain f w).sum (fun _ x => x) = w.sum (fun _ x => x) :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

/-- The whole "half on each of two elements" is not the image of the whole "all on the first element"
under any action on the elements. -/
theorem mixing_not_from_elements :
    ¬ ∃ f : Fin 2 → Fin 2, Finsupp.mapDomain f (Finsupp.single (0 : Fin 2) (1 : ℝ))
      = Finsupp.single 0 (1 / 2) + Finsupp.single 1 (1 / 2) := by
  rintro ⟨f, hf⟩
  rw [Finsupp.mapDomain_single] at hf
  have h0 := congrArg (fun w => w 0) hf
  have h1 := congrArg (fun w => w 1) hf
  simp only [Finsupp.add_apply, Finsupp.single_apply] at h0 h1
  by_cases h : f 0 = 0
  · rw [h] at h1; norm_num at h1
  · rw [if_neg h] at h0; norm_num at h0

end

end AbstractPhysics.AbstractStructure.Composition
