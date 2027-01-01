import ArithmeticTensor.InvariantAggregates

/-!
# The criterion for an invariant mean on bounded real functions

The topical paper on arithmetic tensor geometry, chapter 2. The space is that of the bounded real functions on a set `X` (written as the
bounded continuous functions for the discrete topology). For a family of self-maps the differences
`f - f ∘ R` span a subspace; a positive normalized linear functional that is unchanged by every
self-map of the family exists exactly when no element of that subspace is bounded below by a
positive number.

* `supB` — the supremum of a bounded function; `supB_hom`, `supB_add`, `supB_one`, `supB_neg_one`.
* `differences` — the span of the differences.
* `invariant_mean_exists` — sufficiency.
* `invariant_mean_excludes` — necessity.
* `invariant_mean_one_generator` — one arbitrary self-map always admits an invariant mean.
* `no_mean_two_collapsing_maps_bounded` — two collapsing maps admit no common normalized invariant
  linear functional on the bounded functions.
-/

set_option linter.unusedSectionVars false

namespace ArithmeticTensor

open BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

/-- Composition of a bounded function with a self-map. -/
noncomputable def compMap (f : X →ᵇ ℝ) (R : X → X) : X →ᵇ ℝ :=
  f.compContinuous ⟨R, continuous_of_discreteTopology⟩

@[simp] theorem compMap_apply (f : X →ᵇ ℝ) (R : X → X) (x : X) : compMap f R x = f (R x) := rfl

/-- The supremum of a bounded function. -/
noncomputable def supB (f : X →ᵇ ℝ) : ℝ := ⨆ x, f x

theorem bddAbove_range (f : X →ᵇ ℝ) : BddAbove (Set.range fun x => f x) :=
  ⟨‖f‖, by rintro _ ⟨x, rfl⟩; exact (le_abs_self _).trans (f.norm_coe_le_norm x)⟩

theorem le_supB (f : X →ᵇ ℝ) (x : X) : f x ≤ supB f := le_ciSup (bddAbove_range f) x

variable [Nonempty X]

theorem supB_le (f : X →ᵇ ℝ) (c : ℝ) (h : ∀ x, f x ≤ c) : supB f ≤ c := ciSup_le h

theorem supB_hom (c : ℝ) (hc : 0 < c) (f : X →ᵇ ℝ) : supB (c • f) = c * supB f := by
  unfold supB
  have h : ∀ x, (c • f) x = c * f x := fun x => rfl
  simp_rw [h]
  rw [Real.mul_iSup_of_nonneg hc.le]

theorem supB_add (f g : X →ᵇ ℝ) : supB (f + g) ≤ supB f + supB g :=
  supB_le _ _ fun x => add_le_add (le_supB f x) (le_supB g x)

theorem supB_one : supB (1 : X →ᵇ ℝ) = 1 := by
  unfold supB
  simp

theorem supB_neg_one : supB (-(1 : X →ᵇ ℝ)) = -1 := by
  unfold supB
  simp

/-- The span of the differences `f - f ∘ R` for the self-maps of a family. -/
def differences (Rs : Set (X → X)) : Submodule ℝ (X →ᵇ ℝ) :=
  Submodule.span ℝ {g | ∃ R ∈ Rs, ∃ f : X →ᵇ ℝ, g = f - compMap f R}

theorem invariant_mean_exists (Rs : Set (X → X))
    (hno : ∀ b ∈ differences Rs, ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ b x) :
    ∃ M : (X →ᵇ ℝ) →ₗ[ℝ] ℝ, M 1 = 1 ∧ (∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ M f) ∧
      ∀ R ∈ Rs, ∀ f : X →ᵇ ℝ, M (compMap f R) = M f := by
  have hB : ∀ b ∈ differences Rs, 0 ≤ supB b := by
    intro b hb
    by_contra hneg
    rw [not_le] at hneg
    refine hno (-b) ((differences Rs).neg_mem hb) ⟨-supB b, by linarith, fun x => ?_⟩
    have := le_supB b x
    show -supB b ≤ -(b x)
    linarith
  obtain ⟨M, h1, hz, _, hpos⟩ := mean_of_no_positive_difference supB supB_hom supB_add 1 supB_one
    supB_neg_one (differences Rs) hB
  refine ⟨M, h1, fun f hf => hpos f ?_, fun R hR f => ?_⟩
  · apply supB_le
    intro x
    show -(f x) ≤ 0
    linarith [hf x]
  · have hmem : f - compMap f R ∈ differences Rs := Submodule.subset_span ⟨R, hR, f, rfl⟩
    have := hz _ hmem
    rw [map_sub] at this
    linarith

theorem invariant_mean_excludes (Rs : Set (X → X)) (M : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (h1 : M 1 = 1)
    (hpos : ∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ M f)
    (hinv : ∀ R ∈ Rs, ∀ f : X →ᵇ ℝ, M (compMap f R) = M f) (b : X →ᵇ ℝ)
    (hb : b ∈ differences Rs) : ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ x, ε ≤ b x := by
  rintro ⟨ε, hε, hbε⟩
  have hz : ∀ g ∈ differences Rs, M g = 0 := by
    intro g hg
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨R, hR, f, rfl⟩
      rw [map_sub, hinv R hR f, sub_self]
    · exact map_zero M
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [map_smul, hx, smul_zero]
  refine no_mean_of_positive_difference M 1 h1 (fun f => ∀ x, 0 ≤ f x) hpos (differences Rs) hz b hb
    ε hε ?_
  intro x
  show 0 ≤ b x - ε * 1
  linarith [hbε x]

theorem invariant_mean_one_generator (R : X → X) :
    ∃ M : (X →ᵇ ℝ) →ₗ[ℝ] ℝ, M 1 = 1 ∧ (∀ f : X →ᵇ ℝ, (∀ x, 0 ≤ f x) → 0 ≤ M f) ∧
      ∀ f : X →ᵇ ℝ, M (compMap f R) = M f := by
  have hform : ∀ b ∈ differences {R}, ∃ g : X →ᵇ ℝ, b = g - compMap g R := by
    intro b hb
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨R', hR', f, rfl⟩
      rw [Set.mem_singleton_iff] at hR'
      subst hR'
      exact ⟨f, rfl⟩
    · exact ⟨0, by ext x; simp⟩
    · rintro x y _ _ ⟨g1, rfl⟩ ⟨g2, rfl⟩
      exact ⟨g1 + g2, by ext x; simp; ring⟩
    · rintro c x _ ⟨g, rfl⟩
      exact ⟨c • g, by ext x; simp; ring⟩
  obtain ⟨M, h1, hpos, hinv⟩ := invariant_mean_exists {R} (by
    intro b hb
    obtain ⟨g, rfl⟩ := hform b hb
    rintro ⟨ε, hε, hbε⟩
    exact one_generator_no_positive_difference R (fun x => g x) ‖g‖ (fun x => g.norm_coe_le_norm x)
      ε hε (fun x => by simpa using hbε x))
  exact ⟨M, h1, hpos, fun f => hinv R rfl f⟩

/-- Two maps that send everything to two different points admit no common normalized invariant
linear functional on the bounded functions. -/
theorem no_mean_two_collapsing_maps_bounded (a b : X) (hab : a ≠ b)
    (M : (X →ᵇ ℝ) →ₗ[ℝ] ℝ) (h1 : M 1 = 1)
    (ha : ∀ f : X →ᵇ ℝ, M (compMap f fun _ => a) = M f)
    (hb : ∀ f : X →ᵇ ℝ, M (compMap f fun _ => b) = M f) : False := by
  classical
  have key : ∀ (c : X) (f : X →ᵇ ℝ), M (compMap f fun _ => c) = f c := by
    intro c f
    have h : compMap f (fun _ => c) = f c • (1 : X →ᵇ ℝ) := by
      ext x
      simp
    rw [h, map_smul, h1]
    simp
  let f : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => if x = a then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ 1 (by
      intro x y
      simp only [ContinuousMap.coe_mk]
      split_ifs <;> simp [Real.dist_eq])
  have e1 : M f = f a := by rw [← ha f, key]
  have e2 : M f = f b := by rw [← hb f, key]
  have fa : f a = 1 := by simp [f]
  have fb : f b = 0 := by simp [f, Ne.symm hab]
  have h := e1.symm.trans e2
  rw [fa, fb] at h
  exact one_ne_zero h

end ArithmeticTensor
