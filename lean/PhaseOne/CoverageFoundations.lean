import Mathlib
import AbstractPhysics.AbstractStructure.Representation.OperationalEquivalence
import AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.CompositeComparisons
import PhaseOne.FurtherParts
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ModelGeometry
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.UnificationResults
import AbstractPhysics.Unification.FurtherStatements.BoundsAndIntegrals
import AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.ActionFunctionals
import AbstractPhysics.QuantumPhysics.QuantumMechanics.CorrelationsAndInterference
import AbstractPhysics.SpacetimePhysics.Kinematics.CollinearMatrix
import PhaseOne.FoundationGeneral
import AbstractPhysics.AbstractStructure.Dynamics.DiscreteGeneration
import AbstractPhysics.AbstractStructure.CoreForms.BridgeAndDefect
import AbstractPhysics.AbstractStructure.Action.ScalePairings

/-!
# Foundations: formal statements for steps of derivations

Statements of the paper on the foundations, each for one step of the derivation of the numbered
statement named. The declarations are listed by statement.

* I.01.X02 — `mod6_does_not_reflect_instances`: reduction modulo 6 carries instances and does not
  reflect them.
* I.02.X02 — `matrix_witness_invertible`: both actions of the example are invertible.
* I.02.X03 — `not_cancellable_derivatives`: `G' = X G` and `(X G)' = K G`, entry by entry.
* I.03.T02 — `local_actions_same_member_fail`, `dependent_change_fails_to_commute`: the two
  failures of commutation.
* I.03.X02 — `wagg_fold`, `wagg_not_injective`: a family of any size; the aggregation is not
  invertible.
* I.03.P01, I.17.T02, I.18.T03 — `aggregate_map_eq_law`, `mean_descends_iff_affine`: the map of
  the aggregates can only be the law itself; `mean_commutes_on_convex_iff_affine`: a law on a
  convex set of values of the line.
* I.03.T05 — `difference_shift_twisted`, `discrete_identity_from_twisted`: the difference with the
  shift is an instance of the twisted rule.
* I.20.T02 — `reading_stays_zero_on_interval`, `reading_zero_negative_clauses`: a general interval
  and base parameter; the two negative clauses.
* I.04.T01 — `preserving_map_set_equalities`, `preserving_maps_closed`,
  `preserving_map_not_invertible`.
* I.05.T04 — `squared_residual_first_variation`: `Mᵀ M G` is the first variation.
* I.08.D03 — `packet_acceleration`, `packet_acceleration_at_rest`: the chain rule behind the
  inertia at rest.
* I.06.T04 — `composable_not_differentiable`, `propagator_derivative`.
* I.07.D02 — `conserved_iff_generator`: conservation by `exp (t H)` exactly when `Q ∘ H = 0`.
* I.13.C01 — `entropy_heat_balance_rate`, `entropy_heat_balance_nonneg`,
  `gibbs_weights_brackets_vanish`, `production_zero_iff_gibbs`.
* I.14.T02 — `commutes_with_projections`, `projections_commute_iff_operators_commute`.
* I.14.T04 — `weights_of_sets`.
* I.15.D01 — `effect_le_one`. I.15.X01 — `resolution_pow`, `spectral_weights_read_polynomials`.
* I.15.T06 — `chsh_selfAdjoint`, `state_selfAdjoint_im`, `chsh_expectation_le`,
  `chsh_quantum_bound`.
* I.21.D01, I.21.T01 (1), partial actions — `runPartial`, `partialRecord`, `PartialIndist`,
  `partialIndist_iff`, `partialOpSetoid`, `OptionCorr`, `PartialFullEquivalence`,
  `partial_correspondence_matches_records`, `partialIndist_act`,
  `partialFullEquivalence_iff_quotient_bijection`, `partialIndist_total_iff`,
  `partialFullEquivalence_total_iff`.
* I.21.T04 — `valuation_not_continuous_prime`, `valuation_discontinuous_at_one`: every prime, and
  the discontinuity as such; `coordinate_map_value`, `coordinate_map_onto_log_rationals`: the
  image.
* I.09.T02 — `transpose_kernel_trivial_iff_columns_span`, `aggregate_positive_iff_columns_span`
  (1); `model_readings_inverted`, `model_reading_not_positive` (2); `scale_acts_alone` (3).
* I.09.P01 — `model_eigenvalues_two`.
* I.11.T04 — `interpolated_metric_positive`.
* I.10.P01 — `scale_measure_invariant_decreasing`.
* I.12.C01 — `collinear_member_form`. I.12.T01 — `reflection_is_opposite_parameter`,
  `generator_odd_under_reflection`. I.12.C02 — `exp_neg_smul_mul_of_sq_eq_one`,
  `exp_smul_of_sq_eq_one`, `hyperbolic_members_are_exponentials`. I.12.C03 —
  `matching_cross_multiplied`. I.12.C04 — `zero_gradient_locally_constant`. I.12.C05 —
  `normalized_velocity_orthogonal`.
* I.16.X02 — `decaying_pair_solution`, `decaying_pair_equal_rates`.
* I.16.T03, I.17.T05 — `kernel_invariant_on_infinite_ratios`,
  `induced_scale_action_iff_projections`.
* I.17.T01 — `whole_of_acted_elements`.
* I.17.C01 — `mixture_four_point`, `mixture_two_point_second`, `mixture_four_point_summable`,
  `mixture_four_point_counterexample`.
-/

namespace PhaseOne.CoverageFoundations

open AbstractPhysics.AbstractStructure.DiscreteAndContinuous
open AbstractPhysics.AbstractStructure.Representation

/-! ## I.21.D01, I.21.T01 (1): partial actions -/

section PartialActions

universe u v w

variable {D : Type u} {C : Type v} {A : Type w} {ι : Type*} {β : Type*}

/-- A finite word of partial actions applied to a state; the first letter acts first. The value is
`none` when some letter of the word is not defined at the state reached. -/
def runPartial {X : Type*} (act : A → X → Option X) : List A → X → Option X
  | [], x => some x
  | a :: w, x => (act a x).bind (runPartial act w)

/-- The complete record of a state under partial actions: for every word, either that the word is
not defined at the state, or the values of all tests after it. -/
def partialRecord {X : Type*} (act : A → X → Option X) (f : ι → X → β) (x : X) :
    List A → Option (ι → β) :=
  fun w => (runPartial act w x).map fun z i => f i z

/-- Two states are indistinguishable under partial actions when their complete records are equal. -/
def PartialIndist {X : Type*} (act : A → X → Option X) (f : ι → X → β) (x y : X) : Prop :=
  partialRecord act f x = partialRecord act f y

/-- I.21.T01, the notion of indistinguishable states for partial actions: equal records say exactly
that every word is defined at both states or at neither, and that every test after every word
defined at both agrees. -/
theorem partialIndist_iff {X : Type*} (act : A → X → Option X) (f : ι → X → β) (x y : X) :
    PartialIndist act f x y ↔
      ∀ w : List A, ((runPartial act w x).isSome ↔ (runPartial act w y).isSome) ∧
        ∀ x' y', runPartial act w x = some x' → runPartial act w y = some y' →
          ∀ i, f i x' = f i y' := by
  constructor
  · intro h w
    have hw : (runPartial act w x).map (fun z i => f i z) = (runPartial act w y).map fun z i => f i z :=
      congrFun h w
    refine ⟨?_, ?_⟩
    · cases hx : runPartial act w x <;> cases hy : runPartial act w y <;> simp [hx, hy] at hw ⊢
    · intro x' y' hx hy i
      rw [hx, hy] at hw
      simp only [Option.map_some, Option.some.injEq] at hw
      exact congrFun hw i
  · intro h
    funext w
    obtain ⟨h1, h2⟩ := h w
    show (runPartial act w x).map (fun z i => f i z) = (runPartial act w y).map fun z i => f i z
    cases hx : runPartial act w x <;> cases hy : runPartial act w y
    · rfl
    · simp [hx, hy] at h1
    · simp [hx, hy] at h1
    · simp only [Option.map_some, Option.some.injEq]
      funext i
      exact h2 _ _ hx hy i

/-- The operational quotient of a model with partial actions. -/
def partialOpSetoid {X : Type*} (act : A → X → Option X) (f : ι → X → β) : Setoid X :=
  Setoid.ker (partialRecord act f)

/-- Two optional states correspond under a relation: both are absent, or both are present and
related. -/
def OptionCorr {X Y : Type*} (r : X → Y → Prop) : Option X → Option Y → Prop
  | some x, some y => r x y
  | none, none => True
  | _, _ => False

/-- I.21.D01 with partial actions: a correspondence that reaches every state of both models,
preserves every reading, and is preserved by every action, an action being defined on a state
exactly when it is defined on the corresponding states. -/
def PartialFullEquivalence (actD : A → D → Option D) (fD : ι → D → β) (actC : A → C → Option C)
    (fC : ι → C → β) : Prop :=
  ∃ ρ : D → C → Prop, (∀ x, ∃ y, ρ x y) ∧ (∀ y, ∃ x, ρ x y) ∧
    (∀ x y, ρ x y → ∀ i, fD i x = fC i y) ∧
    (∀ x y a, ρ x y → OptionCorr ρ (actD a x) (actC a y))

theorem partialRecord_nil {X : Type*} (act : A → X → Option X) (f : ι → X → β) (x : X) :
    partialRecord act f x [] = some fun i => f i x := rfl

theorem partialRecord_cons {X : Type*} (act : A → X → Option X) (f : ι → X → β) (x : X) (a : A)
    (w : List A) :
    partialRecord act f x (a :: w) = (act a x).bind fun z => partialRecord act f z w := by
  unfold partialRecord
  simp only [runPartial]
  cases act a x <;> rfl

/-- A correspondence that preserves readings and is preserved by partial actions matches complete
records. -/
theorem partial_correspondence_matches_records (actD : A → D → Option D) (fD : ι → D → β)
    (actC : A → C → Option C) (fC : ι → C → β) (ρ : D → C → Prop)
    (hf : ∀ x y, ρ x y → ∀ i, fD i x = fC i y)
    (ha : ∀ x y a, ρ x y → OptionCorr ρ (actD a x) (actC a y)) (x : D) (y : C) (h : ρ x y) :
    partialRecord actD fD x = partialRecord actC fC y := by
  funext w
  induction w generalizing x y with
  | nil =>
    rw [partialRecord_nil, partialRecord_nil]
    congr 1
    funext i
    exact hf x y h i
  | cons a w ih =>
    rw [partialRecord_cons, partialRecord_cons]
    have h' := ha x y a h
    cases hx : actD a x <;> cases hy : actC a y <;> rw [hx, hy] at h'
    · rfl
    · exact h'.elim
    · exact h'.elim
    · exact ih _ _ h'

/-- Indistinguishable states are carried by a partial action to indistinguishable states, and the
action is defined at both or at neither. -/
theorem partialIndist_act {X : Type*} (act : A → X → Option X) (f : ι → X → β) (x y : X) (a : A)
    (h : PartialIndist act f x y) : OptionCorr (PartialIndist act f) (act a x) (act a y) := by
  have key : ∀ w, partialRecord act f x (a :: w) = partialRecord act f y (a :: w) :=
    fun w => congrFun h (a :: w)
  simp only [partialRecord_cons] at key
  cases hx : act a x <;> cases hy : act a y <;> rw [hx, hy] at key
  · trivial
  · have := key []
    simp [partialRecord_nil] at this
  · have := key []
    simp [partialRecord_nil] at this
  · show PartialIndist act f _ _
    funext w
    simpa using key w

/-- I.21.T01 (1) for partial actions: a full equivalence in the sense of I.21.D01, with the clause
on definedness, exists exactly when there is a bijection of the operational quotients that keeps
every reading and intertwines every action, each action being defined at a state exactly when it
is defined at the states of the corresponding class. -/
theorem partialFullEquivalence_iff_quotient_bijection (actD : A → D → Option D) (fD : ι → D → β)
    (actC : A → C → Option C) (fC : ι → C → β) :
    PartialFullEquivalence actD fD actC fC ↔
      ∃ e : Quotient (partialOpSetoid actD fD) ≃ Quotient (partialOpSetoid actC fC),
        ∀ x y, e (Quotient.mk _ x) = Quotient.mk _ y →
          (∀ i, fD i x = fC i y) ∧
          ∀ a, OptionCorr (fun x' y' => e (Quotient.mk _ x') = Quotient.mk _ y')
            (actD a x) (actC a y) := by
  constructor
  · rintro ⟨ρ, hl, hr, hf, ha⟩
    have m := partial_correspondence_matches_records actD fD actC fC ρ hf ha
    choose φ hφ using hl
    choose ψ hψ using hr
    let e : Quotient (partialOpSetoid actD fD) ≃ Quotient (partialOpSetoid actC fC) :=
      { toFun := Quotient.map φ (fun x x' (h : partialRecord actD fD x = partialRecord actD fD x') =>
          show partialRecord actC fC (φ x) = partialRecord actC fC (φ x') by
            rw [← m x _ (hφ x), ← m x' _ (hφ x'), h])
        invFun := Quotient.map ψ (fun y y' (h : partialRecord actC fC y = partialRecord actC fC y') =>
          show partialRecord actD fD (ψ y) = partialRecord actD fD (ψ y') by
            rw [m _ y (hψ y), m _ y' (hψ y'), h])
        left_inv := by
          intro q
          induction q using Quotient.inductionOn with
          | _ x =>
            apply Quotient.sound
            show partialRecord actD fD (ψ (φ x)) = partialRecord actD fD x
            rw [m _ _ (hψ (φ x)), m x _ (hφ x)]
        right_inv := by
          intro q
          induction q using Quotient.inductionOn with
          | _ y =>
            apply Quotient.sound
            show partialRecord actC fC (φ (ψ y)) = partialRecord actC fC y
            rw [← m _ _ (hφ (ψ y)), m _ y (hψ y)] }
    refine ⟨e, fun x y hxy => ?_⟩
    have hy : partialRecord actC fC (φ x) = partialRecord actC fC y := Quotient.exact hxy
    constructor
    · intro i
      rw [hf x (φ x) (hφ x) i]
      have := congrFun hy []
      simp only [partialRecord_nil, Option.some.injEq] at this
      exact congrFun this i
    · intro a
      have h1 := ha x (φ x) a (hφ x)
      have h2 := partialIndist_act actC fC (φ x) y a hy
      cases hx : actD a x <;> cases hz : actC a (φ x) <;> cases hy' : actC a y <;>
        rw [hx, hz] at h1 <;> rw [hz, hy'] at h2 <;>
        try (first | trivial | exact h1.elim | exact h2.elim)
      rename_i x' z z'
      show e (Quotient.mk _ x') = Quotient.mk _ z'
      apply Quotient.sound
      show partialRecord actC fC (φ x') = partialRecord actC fC z'
      rw [← m x' _ (hφ x'), m x' z h1]
      exact h2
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

/-- For actions defined on every state the record with partial actions carries the same
information as the complete record: indistinguishable states are the states with equal
continuations. -/
theorem partialIndist_total_iff {X : Type*} (act : A → X → X) (f : ι → X → β) (x y : X) :
    PartialIndist (fun a z => some (act a z)) f x y ↔ ContEquiv act f x y := by
  have hrun : ∀ (w : List A) (z : X),
      runPartial (fun a z => some (act a z)) w z = some (run act w z) := by
    intro w
    induction w with
    | nil => intro z; rfl
    | cons a w ih => intro z; simp only [runPartial, run, Option.bind_some, ih]
  constructor
  · intro h i w
    have := congrFun h w
    simp only [partialRecord, hrun, Option.map_some, Option.some.injEq] at this
    exact congrFun this i
  · intro h
    funext w
    simp only [partialRecord, hrun, Option.map_some, Option.some.injEq]
    funext i
    exact h i w

/-- For actions defined on every state the full equivalence with partial actions is the full
equivalence of the total case. -/
theorem partialFullEquivalence_total_iff (actD : A → D → D) (fD : ι → D → β) (actC : A → C → C)
    (fC : ι → C → β) :
    PartialFullEquivalence (fun a x => some (actD a x)) fD (fun a y => some (actC a y)) fC ↔
      FullEquivalence actD fD actC fC := by
  constructor
  · rintro ⟨ρ, hl, hr, hf, ha⟩
    exact ⟨ρ, hl, hr, hf, fun x y a h => ha x y a h⟩
  · rintro ⟨ρ, hl, hr, hf, ha⟩
    exact ⟨ρ, hl, hr, hf, fun x y a h => ha x y a h⟩

end PartialActions

/-! ## I.03.P01, I.17.T02, I.18.T03: the map of the aggregates -/

/-- I.03.P01, the step "a family of equal values shows that the map of the aggregates can only be
the change of values itself": a map `V` of aggregates that agrees with the weighted mean of the
transformed members, for one-member families, is `F`. -/
theorem aggregate_map_eq_law (F V : ℝ → ℝ)
    (h : ∀ (ι : Type) (s : Finset ι) (w x : ι → ℝ), s.Nonempty → (∀ i ∈ s, 0 < w i) →
      V ((∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i) = (∑ i ∈ s, w i * F (x i)) / ∑ i ∈ s, w i) :
    V = F := by
  funext c
  have := h Unit {()} (fun _ => 1) (fun _ => c) ⟨(), Finset.mem_singleton_self _⟩
    (fun _ _ => one_pos)
  simpa using this

/-- I.03.P01 and I.18.T03 with an arbitrary map of the aggregates: a change of values `F` applied
to every member descends along the weighted mean, to some map `V` of the aggregates, for all
finite families and all positive weights, exactly when `F` is affine (law on the whole line). -/
theorem mean_descends_iff_affine (F : ℝ → ℝ) :
    (∃ V : ℝ → ℝ, ∀ (ι : Type) (s : Finset ι) (w x : ι → ℝ), s.Nonempty → (∀ i ∈ s, 0 < w i) →
        V ((∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i) = (∑ i ∈ s, w i * F (x i)) / ∑ i ∈ s, w i)
      ↔ ∀ x, F x = F 0 + x * (F 1 - F 0) := by
  rw [← PhaseOne.mean_commutes_all_families_iff_affine]
  constructor
  · rintro ⟨V, hV⟩
    have := aggregate_map_eq_law F V hV
    subst this
    exact hV
  · intro h
    exact ⟨F, h⟩

/-! ## I.07.D02: conservation by the evolution of a bounded generator -/

section Conservation

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- I.07.D02, the equivalence asserted in the definition: a continuous linear reading `Q` is
conserved by the evolution `exp (t H)` of a bounded linear generator `H`, for every `t`, exactly
when `Q (H v) = 0` for every `v`. -/
theorem conserved_iff_generator (Q : E →L[ℝ] G) (H : E →L[ℝ] E) :
    (∀ (t : ℝ) (v : E), Q (NormedSpace.exp (t • H) v) = Q v) ↔ ∀ v, Q (H v) = 0 := by
  have hd : ∀ (v : E) (t : ℝ), HasDerivAt (fun u : ℝ => Q (NormedSpace.exp (u • H) v))
      (Q (H (NormedSpace.exp (t • H) v))) t := by
    intro v t
    have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) H t
    have h2 := ((Q.comp (ContinuousLinearMap.apply ℝ E v)).hasFDerivAt).comp_hasDerivAt t h1
    exact h2
  constructor
  · intro h v
    have h1 := hd v 0
    have h2 : HasDerivAt (fun u : ℝ => Q (NormedSpace.exp (u • H) v)) 0 0 := by
      have : (fun u : ℝ => Q (NormedSpace.exp (u • H) v)) = fun _ => Q v := funext fun u => h u v
      rw [this]
      exact hasDerivAt_const _ _
    have h3 := h1.unique h2
    simpa using h3
  · intro h t v
    have hdiff : Differentiable ℝ (fun u : ℝ => Q (NormedSpace.exp (u • H) v)) :=
      fun u => (hd v u).differentiableAt
    have hzero : ∀ u, deriv (fun u : ℝ => Q (NormedSpace.exp (u • H) v)) u = 0 := by
      intro u
      rw [(hd v u).deriv]
      exact h _
    have := is_const_of_deriv_eq_zero hdiff hzero t 0
    simpa using this

end Conservation

/-! ## I.21.T04 (4): every prime -/

/-- I.21.T04 (4) for every prime `p`: the ratio `(pⁿ + 1) / pⁿ` differs from one by `p⁻ⁿ`, and its
exponent of `p` is `−n`. -/
theorem valuation_not_continuous_prime (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (hn : 0 < n) :
    (((p : ℚ) ^ n + 1) / (p : ℚ) ^ n - 1 = 1 / (p : ℚ) ^ n) ∧
      padicValRat p (((p : ℚ) ^ n + 1) / (p : ℚ) ^ n) = -n := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h2 : ((p : ℚ) ^ n) ≠ 0 := pow_ne_zero _ hp0
  have h1 : ((p : ℚ) ^ n + 1) ≠ 0 := by positivity
  constructor
  · field_simp
    ring
  · rw [padicValRat.div h1 h2, padicValRat.pow, padicValRat.self hp.out.one_lt]
    have h3 : ((p : ℚ) ^ n + 1) = ((p ^ n + 1 : ℕ) : ℚ) := by push_cast; ring
    rw [h3, padicValRat.of_nat]
    have h4 : ¬ p ∣ p ^ n + 1 := by
      intro hdvd
      have : p ∣ 1 := (Nat.dvd_add_right (dvd_pow_self p hn.ne')).mp hdvd
      exact hp.out.one_lt.ne' (Nat.dvd_one.mp this)
    rw [padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr h4))]
    simp

/-- I.21.T04 (4), the discontinuity as such, for every prime `p`: the ratios `(pⁿ + 1) / pⁿ` tend
to one, where the exponent of `p` is zero, while their exponents of `p` tend to minus infinity. So
the exponent of `p`, as a function of the positive rational ratio, is not continuous at one for the
topology of the real line. -/
theorem valuation_discontinuous_at_one (p : ℕ) [hp : Fact p.Prime] :
    Filter.Tendsto (fun n : ℕ => ((((p : ℚ) ^ n + 1) / (p : ℚ) ^ n : ℚ) : ℝ)) Filter.atTop (nhds 1) ∧
      padicValRat p 1 = 0 ∧
      Filter.Tendsto (fun n : ℕ => padicValRat p (((p : ℚ) ^ n + 1) / (p : ℚ) ^ n))
        Filter.atTop Filter.atBot := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  refine ⟨?_, padicValRat.one, ?_⟩
  · have h : Filter.Tendsto (fun n : ℕ => (1 : ℝ) + ((p : ℝ)⁻¹) ^ n) Filter.atTop (nhds (1 + 0)) := by
      apply Filter.Tendsto.const_add
      apply tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      exact inv_lt_one_of_one_lt₀ hp1
    rw [add_zero] at h
    refine h.congr fun n => ?_
    push_cast
    rw [inv_pow, add_div, div_self (pow_ne_zero n hp0), one_div]
  · have h : ∀ᶠ n : ℕ in Filter.atTop,
        padicValRat p (((p : ℚ) ^ n + 1) / (p : ℚ) ^ n) = -(n : ℤ) := by
      filter_upwards [Filter.eventually_gt_atTop 0] with n hn
      exact (valuation_not_continuous_prime p n hn).2
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm h) ?_
    exact Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop

/-! ## I.09.T02 (1): the columns span -/

section Columns

open Matrix

/-- I.09.T02 (1), the step from "the transpose has trivial kernel" to "the columns span". -/
theorem transpose_kernel_trivial_iff_columns_span {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) :
    (∀ v : Fin n → ℝ, Vᵀ *ᵥ v = 0 → v = 0) ↔ Submodule.span ℝ (Set.range V.col) = ⊤ := by
  rw [← Matrix.range_mulVecLin]
  have hrank : Module.finrank ℝ (LinearMap.range Vᵀ.mulVecLin)
      = Module.finrank ℝ (LinearMap.range V.mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  have hrn := LinearMap.finrank_range_add_finrank_ker Vᵀ.mulVecLin
  have hker : (∀ v : Fin n → ℝ, Vᵀ *ᵥ v = 0 → v = 0) ↔ LinearMap.ker Vᵀ.mulVecLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    exact Iff.rfl
  rw [hker]
  constructor
  · intro h
    apply Submodule.eq_top_of_finrank_eq
    rw [← hrank, ← hrn, h, finrank_bot, add_zero]
  · intro h
    rw [h, finrank_top] at hrank
    rw [← Submodule.finrank_eq_zero]
    omega

/-- I.09.T02 (1) as worded: the aggregate `V Vᵀ` of the local vectors forming the columns of `V` is
positive definite exactly when the columns span. -/
theorem aggregate_positive_iff_columns_span {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) :
    (∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ ((V * Vᵀ) *ᵥ v)) ↔
      Submodule.span ℝ (Set.range V.col) = ⊤ := by
  rw [AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.aggregate_positive_iff,
    transpose_kernel_trivial_iff_columns_span]

end Columns

/-! ## I.15.D01, I.15.X01 -/

section Effects

open Matrix ComplexOrder

/-- I.15.D01, the assertion inside the definition: in a complete family of effects each effect is
at most the identity. -/
theorem effect_le_one {n ι 𝕜 : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] (E : ι → Matrix n n 𝕜) (hE : ∀ i, (E i).PosSemidef) (h1 : ∑ i, E i = 1) (j : ι) :
    (1 - E j).PosSemidef := by
  have h : 1 - E j = ∑ i ∈ Finset.univ.erase j, E i := by
    rw [← h1, ← Finset.add_sum_erase Finset.univ E (Finset.mem_univ j)]
    abel
  rw [h]
  exact Matrix.posSemidef_sum _ fun i _ => hE i

variable {n ι R : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Powers of a quantity with the resolution `Q = ∑ q i • E i` into mutually orthogonal
projections that add to the identity. -/
theorem resolution_pow (E : ι → Matrix n n R) (q : ι → R)
    (hE : ∀ i j, E i * E j = if i = j then E i else 0) (h1 : ∑ i, E i = 1) (k : ℕ) :
    (∑ i, q i • E i) ^ k = ∑ i, q i ^ k • E i := by
  induction k with
  | zero => simp [h1]
  | succ k ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · have hii : E i * E i = E i := by simpa using hE i i
      rw [Matrix.smul_mul, Matrix.mul_smul, hii, smul_smul, pow_succ]
    · intro j _ hji
      have hij : E i * E j = 0 := by simpa [Ne.symm hji] using hE i j
      rw [Matrix.smul_mul, Matrix.mul_smul, hij, smul_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- I.15.X01, the remark in parentheses: for a quantity `Q = ∑ q i • E i` resolved into mutually
orthogonal projections that add to the identity, the weights `Tr (ρ E i)` of its values give the
expectation of every polynomial function of `Q`. -/
theorem spectral_weights_read_polynomials (E : ι → Matrix n n R) (q : ι → R)
    (hE : ∀ i j, E i * E j = if i = j then E i else 0) (h1 : ∑ i, E i = 1) (ρ : Matrix n n R)
    (f : Polynomial R) :
    (ρ * Polynomial.aeval (∑ i, q i • E i) f).trace = ∑ i, f.eval (q i) * (ρ * E i).trace := by
  have key : Polynomial.aeval (∑ i, q i • E i) f = ∑ i, f.eval (q i) • E i := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [map_add, hf, hg, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_add, add_smul]
    | monomial k a =>
      rw [Polynomial.aeval_monomial, resolution_pow E q hE h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        smul_smul]
  rw [key, Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

end Effects

/-! ## I.13.C01 -/

section Exchange

open AbstractPhysics.ClassicalPhysics.StatisticalMechanics

variable {ι : Type*} [Fintype ι]

/-- I.13.C01, the identity between the balance of entropy and heat and the double sum: along a
solution `p` of the equation of jumps `ṗ i = ∑ j (W i j p j − W j i p i)` with positive weights at
the time `t`, the function `S − β Q`, with `S = −∑ p i log p i` and `Q = ∑ p i E i`, has at `t` the
derivative `∑ i ∑ j (W i j p j − W j i p i) (−log p i − β E i)`. -/
theorem entropy_heat_balance_rate (W : ι → ι → ℝ) (E : ι → ℝ) (β : ℝ) (p : ι → ℝ → ℝ) (t : ℝ)
    (hp : ∀ i, 0 < p i t)
    (hd : ∀ i, HasDerivAt (p i) (∑ j, (W i j * p j t - W j i * p i t)) t) :
    HasDerivAt (fun s => -∑ i, p i s * Real.log (p i s) - β * ∑ i, p i s * E i)
      (∑ i, ∑ j, (W i j * p j t - W j i * p i t) * (-Real.log (p i t) - β * E i)) t := by
  have h0 : ∑ i, ∑ j, (W i j * p j t - W j i * p i t) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm, sub_self]
  have hS := entropy_rate p (fun i => ∑ j, (W i j * p j t - W j i * p i t)) t hp hd h0
  have hQ : HasDerivAt (fun s => ∑ i, p i s * E i)
      (∑ i, (∑ j, (W i j * p j t - W j i * p i t)) * E i) t :=
    HasDerivAt.fun_sum fun i _ => (hd i).mul_const (E i)
  have := hS.sub (hQ.const_mul β)
  rw [split (fun i j => W i j * p j t - W j i * p i t) E (fun i => Real.log (p i t)) β]
  exact this

/-- I.13.C01: along every solution of the equation of jumps with positive weights, for positive
rates in detailed balance at `β`, the derivative of `S − β Q` is not negative. -/
theorem entropy_heat_balance_nonneg (W : ι → ι → ℝ) (E : ι → ℝ) (β : ℝ) (p : ι → ℝ → ℝ) (t : ℝ)
    (hW : ∀ i j, 0 < W i j)
    (hdb : ∀ i j, Real.log (W i j) - Real.log (W j i) = β * (E j - E i))
    (hp : ∀ i, 0 < p i t)
    (hd : ∀ i, HasDerivAt (p i) (∑ j, (W i j * p j t - W j i * p i t)) t) :
    0 ≤ deriv (fun s => -∑ i, p i s * Real.log (p i s) - β * ∑ i, p i s * E i) t := by
  rw [(entropy_heat_balance_rate W E β p t hp hd).deriv]
  exact entropy_production_nonneg W E (fun i => p i t) β hW hp hdb

/-- I.13.C01, stationarity of the Gibbs weights: for positive rates in detailed balance at `β`
every bracket `W i j p j − W j i p i` vanishes at the weights `p i = c e^{−β E i}`. -/
theorem gibbs_weights_brackets_vanish {κ : Type*} (W : κ → κ → ℝ) (E : κ → ℝ) (β c : ℝ)
    (hW : ∀ i j, 0 < W i j)
    (hdb : ∀ i j, Real.log (W i j) - Real.log (W j i) = β * (E j - E i)) (i j : κ) :
    W i j * (c * Real.exp (-(β * E j))) - W j i * (c * Real.exp (-(β * E i))) = 0 := by
  have h : W i j = W j i * Real.exp (β * (E j - E i)) := by
    have h1 : Real.log (W i j) = Real.log (W j i) + β * (E j - E i) := by linarith [hdb i j]
    have h2 := congrArg Real.exp h1
    rwa [Real.exp_log (hW i j), Real.exp_add, Real.exp_log (hW j i)] at h2
  rw [h]
  have h3 : Real.exp (β * (E j - E i)) * Real.exp (-(β * E j)) = Real.exp (-(β * E i)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination (W j i * c) * h3

/-- I.13.C01, "with equality exactly at the Gibbs weights": for positive rates in detailed balance
at `β` and positive weights, the double sum vanishes exactly when the weights are proportional to
`e^{−β E i}`. -/
theorem production_zero_iff_gibbs (W : ι → ι → ℝ) (E p : ι → ℝ) (β : ℝ)
    (hW : ∀ i j, 0 < W i j) (hp : ∀ i, 0 < p i)
    (hdb : ∀ i j, Real.log (W i j) - Real.log (W j i) = β * (E j - E i)) :
    ∑ i, ∑ j, (W i j * p j - W j i * p i) * (-Real.log (p i) - β * E i) = 0
      ↔ ∃ c : ℝ, 0 < c ∧ ∀ i, p i = c * Real.exp (-(β * E i)) := by
  rw [entropy_production_eq_zero_iff W E p β hW hp hdb]
  constructor
  · intro hc
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨k⟩⟩
    · exact ⟨1, one_pos, fun i => (hι.false i).elim⟩
    · refine ⟨p k * Real.exp (β * E k), mul_pos (hp k) (Real.exp_pos _), fun i => ?_⟩
      have h := gibbs_ratio W E p β hW hp hdb hc i k
      have h1 : Real.log (p i) = Real.log (p k) + (β * E k + -(β * E i)) := by linarith
      have h2 := congrArg Real.exp h1
      rw [Real.exp_log (hp i), Real.exp_add, Real.exp_log (hp k), Real.exp_add] at h2
      rw [h2]; ring
  · rintro ⟨c, _, hc⟩ i j
    have := gibbs_weights_brackets_vanish W E β c hW hdb i j
    rw [hc i, hc j]
    linarith

end Exchange

/-! ## I.17.C01 -/

section TwoModes

open AbstractPhysics.QuantumPhysics.QuantumFieldTheory

/-- I.17.C01, the direct route for a diagonal mixture: in the occupation `(a, b)` the ordered
product for `D` contributes the factor `(a + 1) (b + 1)` with the phase of
`ε₁ + ε₂ + g (a + b + 1)`. -/
theorem mixture_four_point (ε₁ ε₂ g θ : ℝ) (a b : ℕ) :
    heis ε₁ ε₂ g θ lower₁ (heis ε₁ ε₂ g θ lower₂ (raise₂ (raise₁ (basis a b)))) a b
      = ((a : ℂ) + 1) * ((b : ℂ) + 1) * ph (θ * (ε₁ + ε₂ + g * (a + b + 1))) := by
  rw [lower_evolved]
  simp only [lower₁]
  rw [lower₂_evolved]
  have h : θ * (ε₁ + ε₂ + g * (a + b + 1))
      = θ * (ε₁ + g * (b : ℕ)) + θ * (ε₂ + g * ((a + 1 : ℕ) : ℝ)) := by
    push_cast; ring
  rw [h, ph_add]
  simp only [lower₂, raise₂, raise₁, basis, and_self, ite_true, mul_one]
  have h1 := sqrt_mul_self_cast a
  have h2 := sqrt_mul_self_cast b
  linear_combination (ph (θ * (ε₁ + g * (b : ℕ))) * ph (θ * (ε₂ + g * ((a + 1 : ℕ) : ℝ))))
    * (((b : ℂ) + 1) * h1 + (Real.sqrt (a + 1) : ℂ) * (Real.sqrt (a + 1) : ℂ) * h2)

/-- I.17.C01, the direct route for a diagonal mixture, second mode: in the occupation `(a, b)` the
two-point function of the second mode contributes the factor `b + 1` with the phase of
`ε₂ + g a`. -/
theorem mixture_two_point_second (ε₁ ε₂ g θ : ℝ) (a b : ℕ) :
    heis ε₁ ε₂ g θ lower₂ (raise₂ (basis a b)) a b = ((b : ℂ) + 1) * ph (θ * (ε₂ + g * a)) := by
  rw [lower₂_evolved]
  simp only [lower₂, raise₂, basis]
  simp only [and_self, ite_true, mul_one]
  rw [mul_comm, sqrt_mul_self_cast]

end TwoModes

/-! ## I.03.T02: the two failures of commutation -/

/-- I.03.T02 (1), first failure: two local actions on the same member need not commute. On an
integer member, adding one and then doubling gives `2 g + 2`; in the other order `2 g + 1`. -/
theorem local_actions_same_member_fail {ι : Type*} [DecidableEq ι] (G : ι → ℤ) (i : ι) :
    PhaseOne.localAct i (fun g => 2 * g) (PhaseOne.localAct i (fun g => g + 1) G) i = 2 * G i + 2 ∧
    PhaseOne.localAct i (fun g => g + 1) (PhaseOne.localAct i (fun g => 2 * g) G) i = 2 * G i + 1 ∧
    PhaseOne.localAct i (fun g => 2 * g) (PhaseOne.localAct i (fun g => g + 1) G)
      ≠ PhaseOne.localAct i (fun g => g + 1) (PhaseOne.localAct i (fun g => 2 * g) G) := by
  have h1 : PhaseOne.localAct i (fun g => 2 * g) (PhaseOne.localAct i (fun g => g + 1) G) i
      = 2 * G i + 2 := by
    simp only [PhaseOne.localAct, Function.update_self]; ring
  have h2 : PhaseOne.localAct i (fun g => g + 1) (PhaseOne.localAct i (fun g => 2 * g) G) i
      = 2 * G i + 1 := by
    simp only [PhaseOne.localAct, Function.update_self]
  refine ⟨h1, h2, fun h => ?_⟩
  have := congrFun h i
  rw [h1, h2] at this
  omega

/-- I.03.T02 (1), second failure: a change of one member that depends on another member need not
commute with a change of that other member. With the first member replaced by the sum of the two,
and the second member increased by one, the two orders give `(g₁ + g₂, g₂ + 1)` and
`(g₁ + g₂ + 1, g₂ + 1)`. -/
theorem dependent_change_fails_to_commute (g₁ g₂ : ℤ) :
    let S : ℤ × ℤ → ℤ × ℤ := fun g => (g.1 + g.2, g.2)
    let T : ℤ × ℤ → ℤ × ℤ := fun g => (g.1, g.2 + 1)
    T (S (g₁, g₂)) = (g₁ + g₂, g₂ + 1) ∧ S (T (g₁, g₂)) = (g₁ + g₂ + 1, g₂ + 1) ∧
      T (S (g₁, g₂)) ≠ S (T (g₁, g₂)) := by
  intro S T
  refine ⟨rfl, ?_, ?_⟩
  · simp only [S, T, Prod.mk.injEq, and_true]; ring
  · simp only [S, T, ne_eq, Prod.mk.injEq, and_true]; omega

/-! ## I.03.T05: the difference and the shift -/

section Twisted

variable {R : Type*} [Ring R]

/-- I.03.T05: on sequences with the product of members, the difference `D x n = x (n+1) − x n` is
additive and satisfies the twisted product rule `D (x y) = D x · y + σ x · D y` with `σ` the
shift. -/
theorem difference_shift_twisted (x y : ℕ → R) :
    ((fun n => (x + y) (n + 1) - (x + y) n) = (fun n => x (n + 1) - x n) + fun n => y (n + 1) - y n) ∧
    ((fun n => (x * y) (n + 1) - (x * y) n)
      = (fun n => x (n + 1) - x n) * y + (fun n => x (n + 1)) * fun n => y (n + 1) - y n) := by
  constructor
  · funext n; simp only [Pi.add_apply]; abel
  · funext n; simp only [Pi.mul_apply, Pi.add_apply]; noncomm_ring

/-- I.03.T05: the discrete identity as an instance of the twisted identity. For the one-step
generation `G (n+1) = (1 + B n) G n` the second difference of `G` is
`(B (n+1) − B n + B (n+1) B n) G n`; the quadratic term is `B (n+1) B n`. The proof applies
`twisted_generator_identity` with the difference and the shift. -/
theorem discrete_identity_from_twisted (G B : ℕ → R) (h : ∀ n, G (n + 1) = (1 + B n) * G n) (n : ℕ) :
    (G (n + 2) - G (n + 1)) - (G (n + 1) - G n) = (B (n + 1) - B n + B (n + 1) * B n) * G n := by
  have key := AbstractPhysics.AbstractStructure.Dynamics.twisted_generator_identity
    (R := ℕ → R) (fun x n => x (n + 1) - x n) (fun x n => x (n + 1))
    (fun x y => (difference_shift_twisted x y).2) G B
    (by funext n; simp only [Pi.mul_apply]; rw [h n]; noncomm_ring)
  have := congrFun key n
  simpa only [Pi.mul_apply, Pi.add_apply] using this

end Twisted

/-! ## I.02.X03: the derivatives -/

/-- I.02.X03, the derivatives: for `X = diag(1, 0)`, `K = diag(1, 2)` and `G(t) = diag(eᵗ, 0)`,
entry by entry, the derivative of `G` is `X G`, and the derivative of `X G` is `K G`. -/
theorem not_cancellable_derivatives (t : ℝ) :
    (∀ i j, HasDerivAt (fun s : ℝ => (!![Real.exp s, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j)
      (((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![Real.exp t, 0; 0, 0]) i j) t) ∧
    (∀ i j, HasDerivAt
      (fun s : ℝ => ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![Real.exp s, 0; 0, 0]) i j)
      (((!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) * !![Real.exp t, 0; 0, 0]) i j) t) := by
  constructor <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.hasDerivAt_exp, hasDerivAt_const]

/-! ## I.16.T03, I.17.T05 -/

section ScaleDescent

open AbstractPhysics.AbstractStructure.Action

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] {K : Type*} [Field K]

omit [DecidableEq n] [Fintype m] in
/-- I.16.T03, "infinitely many ratios suffice": for a linear aggregation `A` and an infinite set
`S` of non-zero ratios, the kernel of `A` is kept by `F r` for every `r` of `S` exactly when it is
kept by every projection. -/
theorem kernel_invariant_on_infinite_ratios (S : Set K) (hS : S.Infinite) (hS0 : ∀ r ∈ S, r ≠ 0)
    (s : Finset ℤ) (P : ℤ → Matrix n n K) (A : Matrix m n K) :
    (∀ r ∈ S, ∀ x : n → K, A.mulVec x = 0 → A.mulVec ((scaleFamily s P r).mulVec x) = 0)
      ↔ ∀ k ∈ s, ∀ x : n → K, A.mulVec x = 0 → A.mulVec ((P k).mulVec x) = 0 := by
  constructor
  · intro h k hk x hx
    funext a
    have hall : ∀ r ∈ S, ∑ j ∈ s, (A.mulVec ((P j).mulVec x)) a * r ^ j = 0 := by
      intro r hr
      have := congrFun (h r hr x hx) a
      unfold scaleFamily at this
      rw [Matrix.sum_mulVec, Matrix.mulVec_sum] at this
      simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Pi.zero_apply] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro j _
      ring
    exact laurent_coefficients_zero_on S hS hS0 s (fun j => (A.mulVec ((P j).mulVec x)) a) hall k hk
  · intro h r _ x hx
    unfold scaleFamily
    rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, h k hk x hx, smul_zero]

/-- I.16.T03, I.17.T05, the existence of the induced action: over an infinite field, a map on the
aggregated readings induced by `F r` exists for every non-zero ratio `r` exactly when the kernel
of the aggregation is kept by every projection. -/
theorem induced_scale_action_iff_projections [Infinite K] (s : Finset ℤ) (P : ℤ → Matrix n n K)
    (A : Matrix m n K) :
    (∀ r : K, r ≠ 0 → ∃ V : (m → K) → (m → K),
        ∀ x : n → K, V (A.mulVec x) = A.mulVec ((scaleFamily s P r).mulVec x))
      ↔ ∀ k ∈ s, ∀ x : n → K, A.mulVec x = 0 → A.mulVec ((P k).mulVec x) = 0 := by
  rw [← kernel_invariant_iff_projections]
  refine forall_congr' fun r => forall_congr' fun _ => ?_
  rw [AbstractPhysics.AbstractStructure.CoreForms.reduced_evolution_iff
    (fun x : n → K => A.mulVec x) (fun x => (scaleFamily s P r).mulVec x)]
  exact equal_aggregates_iff_kernel A (scaleFamily s P r)

end ScaleDescent

/-! ## I.01.X02, I.02.X02, I.03.X02 -/

/-- I.01.X02: reduction of the integers modulo 6 is a map of the structures of multiplication; it
carries the instance `2 · 0 = 3 · 0`; and the instance `2 · 3 = 4 · 3` of the integers modulo 6 is
not the image of an instance `a g = b g`, `a ≠ b`, of the integers. -/
theorem mod6_does_not_reflect_instances :
    (∀ a b : ℤ, ((a * b : ℤ) : ZMod 6) = (a : ZMod 6) * (b : ZMod 6)) ∧
    (((2 : ℤ) : ZMod 6) * ((0 : ℤ) : ZMod 6) = ((3 : ℤ) : ZMod 6) * ((0 : ℤ) : ZMod 6)) ∧
    ((2 : ZMod 6) * 3 = 4 * 3 ∧ (2 : ZMod 6) ≠ 4) ∧
    ¬ ∃ a b g : ℤ, a ≠ b ∧ a * g = b * g ∧
      (a : ZMod 6) = 2 ∧ (b : ZMod 6) = 4 ∧ (g : ZMod 6) = 3 := by
  refine ⟨fun a b => Int.cast_mul a b, by simp, ⟨by decide, by decide⟩, ?_⟩
  rintro ⟨a, b, g, hab, h, -, -, hg⟩
  have hg0 : g = 0 := by
    by_contra hne
    exact hab (mul_right_cancel₀ hne h)
  rw [hg0] at hg
  revert hg
  decide

/-- I.02.X02, the remark that both actions are invertible: the matrices `A = 1` and
`B = diag(1, 2)` of the example are units. -/
theorem matrix_witness_invertible :
    IsUnit (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) ∧
      IsUnit (!![1, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℝ) := by
  constructor <;> rw [Matrix.isUnit_iff_isUnit_det] <;> simp [Matrix.det_fin_two]

/-- I.03.X02, a family of any size: aggregating members with positive weights one after the other
gives the total weight and the weighted mean of the family. -/
theorem wagg_fold (l : List (ℚ × ℚ)) (hl : ∀ q ∈ l, 0 < q.1) (p : ℚ × ℚ) (hp : 0 < p.1) :
    l.foldl PhaseOne.wagg p
      = (p.1 + (l.map Prod.fst).sum,
          (p.1 * p.2 + (l.map fun q => q.1 * q.2).sum) / (p.1 + (l.map Prod.fst).sum)) := by
  induction l generalizing p with
  | nil => simp [hp.ne']
  | cons q l ih =>
    have hq : 0 < q.1 := hl q (by simp)
    have hpq : 0 < (PhaseOne.wagg p q).1 := by simp only [PhaseOne.wagg]; positivity
    rw [List.foldl_cons, ih (fun r hr => hl r (by simp [hr])) _ hpq]
    simp only [PhaseOne.wagg, List.map_cons, List.sum_cons]
    have h1 : p.1 + q.1 ≠ 0 := by positivity
    congr 1
    · ring
    · have h2 : (p.1 + q.1) * ((p.1 * p.2 + q.1 * q.2) / (p.1 + q.1)) = p.1 * p.2 + q.1 * q.2 := by
        field_simp
      rw [h2, add_assoc, add_assoc]

/-- I.03.X02, the aggregation is not invertible: `(1, 0) ⊕ (1, 2) = (2, 1) = (1, 1) ⊕ (1, 1)`. -/
theorem wagg_not_injective :
    PhaseOne.wagg (1, 0) (1, 2) = (2, 1) ∧ PhaseOne.wagg (1, 1) (1, 1) = (2, 1) ∧
      ((1, 0) : ℚ × ℚ) ≠ (1, 1) := by
  refine ⟨?_, ?_, by simp⟩ <;> simp only [PhaseOne.wagg, Prod.mk.injEq] <;> norm_num

/-! ## I.05.T04, I.06.T04 -/

section Residual

open Matrix

/-- I.05.T04, the first variation: the derivative of `½ ‖M (G + ε H)‖²` at `ε = 0` is the pairing
of the direction `H` with `Mᵀ M G`. So the stationary points of the squared residual are the `G`
with `Mᵀ M G = 0`. -/
theorem squared_residual_first_variation {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (G H : Fin n → ℝ) :
    HasDerivAt (fun ε : ℝ => (1 / 2 : ℝ) * ((M *ᵥ (G + ε • H)) ⬝ᵥ (M *ᵥ (G + ε • H))))
      (H ⬝ᵥ ((Mᵀ * M) *ᵥ G)) 0 := by
  have hexp : ∀ ε : ℝ, (1 / 2 : ℝ) * ((M *ᵥ (G + ε • H)) ⬝ᵥ (M *ᵥ (G + ε • H)))
      = (1 / 2) * ((M *ᵥ G) ⬝ᵥ (M *ᵥ G)) + ε * ((M *ᵥ H) ⬝ᵥ (M *ᵥ G))
        + ε ^ 2 * ((1 / 2) * ((M *ᵥ H) ⬝ᵥ (M *ᵥ H))) := by
    intro ε
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (M *ᵥ G) (M *ᵥ H)]
    ring
  have hval : H ⬝ᵥ ((Mᵀ * M) *ᵥ G) = (M *ᵥ H) ⬝ᵥ (M *ᵥ G) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hval]
  have hd : HasDerivAt (fun ε : ℝ => (1 / 2) * ((M *ᵥ G) ⬝ᵥ (M *ᵥ G)) + ε * ((M *ᵥ H) ⬝ᵥ (M *ᵥ G))
        + ε ^ 2 * ((1 / 2) * ((M *ᵥ H) ⬝ᵥ (M *ᵥ H))))
      (0 + 1 * ((M *ᵥ H) ⬝ᵥ (M *ᵥ G))
        + (2 * (0 : ℝ) ^ 1 * 1) * ((1 / 2) * ((M *ᵥ H) ⬝ᵥ (M *ᵥ H)))) 0 := by
    refine HasDerivAt.add (HasDerivAt.add (hasDerivAt_const _ _) ?_) ?_
    · exact (hasDerivAt_id (0 : ℝ)).mul_const _
    · exact ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const _
  have hfun : (fun ε : ℝ => (1 / 2 : ℝ) * ((M *ᵥ (G + ε • H)) ⬝ᵥ (M *ᵥ (G + ε • H))))
      = fun ε : ℝ => (1 / 2) * ((M *ᵥ G) ⬝ᵥ (M *ᵥ G)) + ε * ((M *ᵥ H) ⬝ᵥ (M *ᵥ G))
        + ε ^ 2 * ((1 / 2) * ((M *ᵥ H) ⬝ᵥ (M *ᵥ H))) := funext hexp
  rw [hfun]
  convert hd using 1
  ring

end Residual

/-- I.06.T04 (1), a composable family that is not differentiable: with `f b = |b| + 1`, which has
no zero, the family `U b a x = (f b / f a) x` is composable, and for `x ≠ 0` it is not
differentiable in `b` at `b = 0`. -/
theorem composable_not_differentiable (a x : ℝ) (hx : x ≠ 0) :
    (∀ b : ℝ, |b| + 1 ≠ 0) ∧
    (∀ c b a' y : ℝ, (|c| + 1) / (|b| + 1) * ((|b| + 1) / (|a'| + 1) * y) = (|c| + 1) / (|a'| + 1) * y) ∧
    ¬ DifferentiableAt ℝ (fun b : ℝ => (|b| + 1) / (|a| + 1) * x) 0 := by
  have hpos : ∀ b : ℝ, 0 < |b| + 1 := fun b => by positivity
  refine ⟨fun b => (hpos b).ne', ?_, ?_⟩
  · intro c b a' y
    have := (hpos b).ne'
    have := (hpos a').ne'
    field_simp
  · intro h
    have ha := (hpos a).ne'
    have h1 : DifferentiableAt ℝ (fun b : ℝ => ((|b| + 1) / (|a| + 1) * x) * ((|a| + 1) / x) - 1) 0 :=
      (h.mul_const _).sub_const 1
    have h2 : (fun b : ℝ => ((|b| + 1) / (|a| + 1) * x) * ((|a| + 1) / x) - 1) = fun b => |b| := by
      funext b
      field_simp
      ring
    rw [h2] at h1
    exact not_differentiableAt_abs_zero h1

/-- I.06.T04 (2), the derivative of the propagator of frames: where the frame `V` has the
derivative `V'` at `b`, the propagator `U b a = V b * W`, with `W` the inverse of `V a`, has the
derivative `V' * W` in `b`. With `generator_independent_of_start` this gives the generator
`V' (V b)⁻¹`, independent of the start. -/
theorem propagator_derivative {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (V : ℝ → 𝔸)
    (V' W : 𝔸) (b : ℝ) (h : HasDerivAt V V' b) : HasDerivAt (fun s => V s * W) (V' * W) b :=
  h.mul_const W

/-! ## I.12.T01, I.12.C02 -/

section Collinear

open AbstractPhysics.SpacetimePhysics.Kinematics Matrix

/-- I.12.T01: in a one-parameter group of maps each of which has its reflection as inverse, the
reflection of a member is the member at the opposite parameter. -/
theorem reflection_is_opposite_parameter (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (h0 : J 0 = 1)
    (hadd : ∀ η₁ η₂, J (η₁ + η₂) = J η₁ * J η₂) (hrec : ∀ η, (refl * J η * refl) * J η = 1)
    (η : ℝ) : refl * J η * refl = J (-η) := by
  have h1 : J η * J (-η) = 1 := by rw [← hadd, add_neg_cancel, h0]
  calc refl * J η * refl = (refl * J η * refl) * (J η * J (-η)) := by rw [h1, mul_one]
    _ = ((refl * J η * refl) * J η) * J (-η) := by simp only [mul_assoc]
    _ = J (-η) := by rw [hrec, one_mul]

/-- I.12.T01, the step "differentiate `R J(η) R = J(−η)` at zero": if the family is differentiable
at zero, entry by entry, with the derivative `B`, then `R B R = −B`. -/
theorem generator_odd_under_reflection (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hJ : ∀ i j, HasDerivAt (fun η => J η i j) (B i j) 0)
    (hR : ∀ η, refl * J η * refl = J (-η)) : refl * B * refl = -B := by
  have hneg : ∀ i j, HasDerivAt (fun η => J (-η) i j) (-(B i j)) 0 := by
    intro i j
    have h := hJ i j
    rw [← neg_zero] at h
    have := h.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    simpa [Function.comp_def] using this
  have hentry : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2),
      (AbstractPhysics.SpacetimePhysics.Kinematics.refl * M * AbstractPhysics.SpacetimePhysics.Kinematics.refl) i j = (AbstractPhysics.SpacetimePhysics.Kinematics.refl i i * AbstractPhysics.SpacetimePhysics.Kinematics.refl j j) * M i j := by
    intro M i j
    fin_cases i <;> fin_cases j <;>
      simp [AbstractPhysics.SpacetimePhysics.Kinematics.refl, Matrix.mul_apply, Matrix.vecMul,
        dotProduct, Fin.sum_univ_two]
  ext i j
  have hl : HasDerivAt (fun η => (refl * J η * refl) i j) ((refl * B * refl) i j) 0 := by
    simp only [hentry]
    exact (hJ i j).const_mul _
  have hr : HasDerivAt (fun η => (refl * J η * refl) i j) (-(B i j)) 0 := by
    have : (fun η => (refl * J η * refl) i j) = fun η => J (-η) i j := by
      funext η; rw [hR]
    rw [this]
    exact hneg i j
  simpa using hl.unique hr

end Collinear

section HyperbolicExponential

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- For an element whose square is one, `exp (−t N) (cosh t + sinh t N) = 1`. -/
theorem exp_neg_smul_mul_of_sq_eq_one (N : 𝔸) (hN : N * N = 1) (t : ℝ) :
    NormedSpace.exp (t • (-N)) * (Real.cosh t • (1 : 𝔸) + Real.sinh t • N) = 1 := by
  have hd1 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => NormedSpace.exp (u • (-N)))
      (NormedSpace.exp (t • (-N)) * (-N)) t := fun t => hasDerivAt_exp_smul_const (𝕂 := ℝ) (-N) t
  have hd2 : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Real.cosh u • (1 : 𝔸) + Real.sinh u • N)
      (Real.sinh t • (1 : 𝔸) + Real.cosh t • N) t := fun t =>
    ((Real.hasDerivAt_cosh t).smul_const (1 : 𝔸)).add ((Real.hasDerivAt_sinh t).smul_const N)
  have hd : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ => NormedSpace.exp (u • (-N)) * (Real.cosh u • (1 : 𝔸) + Real.sinh u • N)) 0 t := by
    intro t
    have h := (hd1 t).mul (hd2 t)
    convert h using 1
    have e : (-N) * (Real.cosh t • (1 : 𝔸) + Real.sinh t • N)
        + (Real.sinh t • (1 : 𝔸) + Real.cosh t • N) = 0 := by
      rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, neg_mul, hN]
      simp only [smul_neg]
      abel
    rw [mul_assoc, ← mul_add, e, mul_zero]
  have := is_const_of_deriv_eq_zero (fun u => (hd u).differentiableAt) (fun u => (hd u).deriv) t 0
  simpa using this

/-- The exponential of a multiple of an element whose square is one. -/
theorem exp_smul_of_sq_eq_one (M : 𝔸) (hM : M * M = 1) (η : ℝ) :
    NormedSpace.exp (η • M) = Real.cosh η • (1 : 𝔸) + Real.sinh η • M := by
  have h1 := exp_neg_smul_mul_of_sq_eq_one (-M) (by rw [neg_mul_neg, hM]) η
  rw [neg_neg] at h1
  have h2 : (Real.cosh η • (1 : 𝔸) + Real.sinh η • (-M)) * (Real.cosh η • (1 : 𝔸) + Real.sinh η • M)
      = 1 := by
    have hcs : Real.cosh η * Real.cosh η - Real.sinh η * Real.sinh η = 1 := by
      have := Real.cosh_sq η
      nlinarith
    calc (Real.cosh η • (1 : 𝔸) + Real.sinh η • (-M)) * (Real.cosh η • (1 : 𝔸) + Real.sinh η • M)
        = (Real.cosh η * Real.cosh η - Real.sinh η * Real.sinh η) • (1 : 𝔸) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
            smul_smul, neg_mul, hM, smul_neg, sub_smul]
          rw [mul_comm (Real.sinh η) (Real.cosh η)]
          abel
      _ = 1 := by rw [hcs, one_smul]
  calc NormedSpace.exp (η • M)
      = NormedSpace.exp (η • M) * ((Real.cosh η • (1 : 𝔸) + Real.sinh η • (-M))
          * (Real.cosh η • (1 : 𝔸) + Real.sinh η • M)) := by rw [h2, mul_one]
    _ = Real.cosh η • (1 : 𝔸) + Real.sinh η • M := by rw [← mul_assoc, h1, one_mul]

end HyperbolicExponential

section HyperbolicMembers

open AbstractPhysics.SpacetimePhysics.Kinematics Matrix

open scoped Matrix.Norms.Operator in
/-- I.12.C02, "the members are `J(η)`": for `p, q > 0`, with `λ = √(p q)` and `c = √(q / p)`, the
exponential of `(η / λ) B`, `B` the generator with the entries `p`, `q` off the diagonal, is the
hyperbolic matrix `J(η)` with the constant `c`. -/
theorem hyperbolic_members_are_exponentials (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (η : ℝ) :
    NormedSpace.exp ((η / Real.sqrt (p * q)) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      = hyp (Real.sqrt (q / p)) η := by
  obtain ⟨h1, h2⟩ := characteristic_constant p q hp hq
  have hl : 0 < Real.sqrt (p * q) := Real.sqrt_pos.mpr (mul_pos hp hq)
  have hsq : Real.sqrt (p * q) * Real.sqrt (p * q) = p * q := Real.mul_self_sqrt (mul_pos hp hq).le
  set l := Real.sqrt (p * q) with hldef
  have hM : ((1 / l) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      * ((1 / l) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, generator_square, smul_smul, smul_smul]
    have : 1 / l * (1 / l) * (p * q) = 1 := by
      rw [← hsq]; field_simp
    rw [this, one_smul]
  have e : (η / l) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)
      = η • ((1 / l) • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)) := by
    rw [smul_smul]; congr 1; ring
  rw [e]
  refine (exp_smul_of_sq_eq_one _ hM η).trans ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hyp]
  · rw [div_eq_mul_one_div (Real.sinh η), ← h1]; ring
  · rw [← h2]; ring

end HyperbolicMembers

/-! ## I.15.T06 -/

section Correlations

open AbstractPhysics.AbstractStructure.Statistics

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

omit [Algebra ℂ A] [StarModule ℂ A] in
/-- I.15.T06, "`C` is self-adjoint": for self-adjoint `A i`, `B j` with every `A i` commuting with
every `B j`, the element `C = A₁ (B₁ + B₂) + A₂ (B₁ − B₂)` is self-adjoint. -/
theorem chsh_selfAdjoint (A₁ A₂ B₁ B₂ : A) (sA₁ : star A₁ = A₁) (sA₂ : star A₂ = A₂)
    (sB₁ : star B₁ = B₁) (sB₂ : star B₂ = B₂)
    (h11 : B₁ * A₁ = A₁ * B₁) (h12 : B₂ * A₁ = A₁ * B₂)
    (h21 : B₁ * A₂ = A₂ * B₁) (h22 : B₂ * A₂ = A₂ * B₂) :
    star (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)) = A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂) := by
  simp only [star_add, star_mul, star_sub, sA₁, sA₂, sB₁, sB₂]
  rw [add_mul, sub_mul, h11, h12, h21, h22, ← mul_add, ← mul_sub]

/-- The expectation of a self-adjoint element is real. -/
theorem state_selfAdjoint_im (s : State A) (C : A) (hC : star C = C) : (s.φ C).im = 0 := by
  have h := s.map_star C
  rw [hC] at h
  have h2 := congrArg Complex.im h
  simp only [Complex.conj_im] at h2
  linarith

/-- I.15.T06, one half of the step from the identity of the two squares to the bound: the real
part of the expectation of `C` is at most `2 √2` in every state. -/
theorem chsh_expectation_le (s : State A) (A₁ A₂ B₁ B₂ : A) (sA₁ : star A₁ = A₁)
    (sA₂ : star A₂ = A₂) (sB₁ : star B₁ = B₁) (sB₂ : star B₂ = B₂)
    (hA₁ : A₁ * A₁ = 1) (hA₂ : A₂ * A₂ = 1) (hB₁ : B₁ * B₁ = 1) (hB₂ : B₂ * B₂ = 1)
    (h11 : B₁ * A₁ = A₁ * B₁) (h12 : B₂ * A₁ = A₁ * B₂)
    (h21 : B₁ * A₂ = A₂ * B₁) (h22 : B₂ * A₂ = A₂ * B₂) :
    (s.φ (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂))).re ≤ 2 * Real.sqrt 2 := by
  set r : ℝ := Real.sqrt 2 with hr
  have hrr : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hid := AbstractPhysics.Unification.FurtherStatements.two_pairs_sharp_identity
    A₁ A₂ B₁ B₂ r hrr hA₁ hA₂ hB₁ hB₂ h11.symm h12.symm h21.symm h22.symm
  have hstar : ∀ (X Y : A), star X = X → star Y = Y → star (r • X - Y) = r • X - Y := by
    intro X Y hX hY
    rw [star_sub, hY, ← Complex.coe_smul, star_smul, hX]
    simp
  have hX₁ : star (r • A₁ - (B₁ + B₂)) = r • A₁ - (B₁ + B₂) :=
    hstar _ _ sA₁ (by rw [star_add, sB₁, sB₂])
  have hX₂ : star (r • A₂ - (B₁ - B₂)) = r • A₂ - (B₁ - B₂) :=
    hstar _ _ sA₂ (by rw [star_sub, sB₁, sB₂])
  have n₁ := s.nonneg (r • A₁ - (B₁ + B₂))
  have n₂ := s.nonneg (r • A₂ - (B₁ - B₂))
  rw [hX₁] at n₁
  rw [hX₂] at n₂
  have hsum : 0 ≤ (s.φ ((r • A₁ - (B₁ + B₂)) * (r • A₁ - (B₁ + B₂))
      + (r • A₂ - (B₁ - B₂)) * (r • A₂ - (B₁ - B₂)))).re := by
    rw [map_add, Complex.add_re]
    exact add_nonneg n₁ n₂
  rw [hid, map_sub, ← Complex.coe_smul, ← Complex.coe_smul, map_smul, map_smul, s.map_one] at hsum
  simp only [smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at hsum
  nlinarith

/-- I.15.T06, from the identity of the two squares to the bound `2 √2`: for self-adjoint `A i`,
`B j` with squares one and every `A i` commuting with every `B j`, every state has
`|φ(C)|² ≤ 8`, that is `|φ(C)| ≤ 2 √2`. -/
theorem chsh_quantum_bound (s : State A) (A₁ A₂ B₁ B₂ : A) (sA₁ : star A₁ = A₁)
    (sA₂ : star A₂ = A₂) (sB₁ : star B₁ = B₁) (sB₂ : star B₂ = B₂)
    (hA₁ : A₁ * A₁ = 1) (hA₂ : A₂ * A₂ = 1) (hB₁ : B₁ * B₁ = 1) (hB₂ : B₂ * B₂ = 1)
    (h11 : B₁ * A₁ = A₁ * B₁) (h12 : B₂ * A₁ = A₁ * B₂)
    (h21 : B₁ * A₂ = A₂ * B₁) (h22 : B₂ * A₂ = A₂ * B₂) :
    Complex.normSq (s.φ (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂))) ≤ 8 := by
  have hup := chsh_expectation_le s A₁ A₂ B₁ B₂ sA₁ sA₂ sB₁ sB₂ hA₁ hA₂ hB₁ hB₂ h11 h12 h21 h22
  have hlo := chsh_expectation_le s (-A₁) (-A₂) B₁ B₂ (by rw [star_neg, sA₁]) (by rw [star_neg, sA₂])
    sB₁ sB₂ (by rw [neg_mul_neg, hA₁]) (by rw [neg_mul_neg, hA₂]) hB₁ hB₂
    (by rw [mul_neg, neg_mul, h11]) (by rw [mul_neg, neg_mul, h12])
    (by rw [mul_neg, neg_mul, h21]) (by rw [mul_neg, neg_mul, h22])
  have hneg : -A₁ * (B₁ + B₂) + -A₂ * (B₁ - B₂) = -(A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)) := by
    rw [neg_mul, neg_mul, neg_add]
  rw [hneg, map_neg, Complex.neg_re] at hlo
  have him := state_selfAdjoint_im s _
    (chsh_selfAdjoint A₁ A₂ B₁ B₂ sA₁ sA₂ sB₁ sB₂ h11 h12 h21 h22)
  have hrr : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Complex.normSq_apply, him]
  nlinarith

end Correlations

/-! ## I.16.X02, I.17.T01 -/

/-- I.16.X02, the solution for `a ≠ c`: the functions `s(t) = s₀ e^{−ct}` and
`x(t) = x₀ e^{−at} + b s₀ (e^{−ct} − e^{−at}) / (a − c)` satisfy `ṡ = −c s`, `ẋ = −a x + b s` with
the initial values `x₀`, `s₀`. -/
theorem decaying_pair_solution (a b c x₀ s₀ : ℝ) (hac : a ≠ c) (t : ℝ) :
    HasDerivAt (fun τ => s₀ * Real.exp (-(c * τ))) (-c * (s₀ * Real.exp (-(c * t)))) t ∧
    HasDerivAt (fun τ => x₀ * Real.exp (-(a * τ))
        + b * s₀ * (Real.exp (-(c * τ)) - Real.exp (-(a * τ))) / (a - c))
      (-a * (x₀ * Real.exp (-(a * t))
          + b * s₀ * (Real.exp (-(c * t)) - Real.exp (-(a * t))) / (a - c))
        + b * (s₀ * Real.exp (-(c * t)))) t ∧
    x₀ * Real.exp (-(a * 0)) + b * s₀ * (Real.exp (-(c * 0)) - Real.exp (-(a * 0))) / (a - c) = x₀ ∧
    s₀ * Real.exp (-(c * 0)) = s₀ := by
  have he : ∀ k : ℝ, HasDerivAt (fun τ : ℝ => Real.exp (-(k * τ))) (-k * Real.exp (-(k * t))) t := by
    intro k
    have h1 : HasDerivAt (fun τ : ℝ => -(k * τ)) (-k) t := by
      have h := (hasDerivAt_id t).const_mul (-k)
      simp only [mul_one] at h
      convert h using 1
      funext τ
      simp
    have h2 := h1.exp
    convert h2 using 1
    ring
  have hne : a - c ≠ 0 := sub_ne_zero.mpr hac
  refine ⟨?_, ?_, by simp, by simp⟩
  · convert (he c).const_mul s₀ using 1
    ring
  · convert ((he a).const_mul x₀).add ((((he c).sub (he a)).const_mul (b * s₀)).div_const (a - c))
      using 1
    field_simp
    ring

/-- I.16.X02, the case `a = c`: the functions `s(t) = s₀ e^{−at}` and
`x(t) = x₀ e^{−at} + b s₀ t e^{−at}` satisfy `ṡ = −a s`, `ẋ = −a x + b s` with the initial values
`x₀`, `s₀`. Two states with the same initial `x` and initial scales `s₁`, `s₂` then differ by
`b (s₁ − s₂) t e^{−at}`, which is not zero for `b ≠ 0`, `s₁ ≠ s₂` and `t ≠ 0`. -/
theorem decaying_pair_equal_rates (a b x₀ s₀ : ℝ) (t : ℝ) :
    HasDerivAt (fun τ => s₀ * Real.exp (-(a * τ))) (-a * (s₀ * Real.exp (-(a * t)))) t ∧
    HasDerivAt (fun τ => x₀ * Real.exp (-(a * τ)) + b * s₀ * τ * Real.exp (-(a * τ)))
      (-a * (x₀ * Real.exp (-(a * t)) + b * s₀ * t * Real.exp (-(a * t)))
        + b * (s₀ * Real.exp (-(a * t)))) t ∧
    x₀ * Real.exp (-(a * 0)) + b * s₀ * 0 * Real.exp (-(a * 0)) = x₀ ∧
    (∀ s₁ s₂ : ℝ, b ≠ 0 → s₁ ≠ s₂ → t ≠ 0 →
      (x₀ * Real.exp (-(a * t)) + b * s₁ * t * Real.exp (-(a * t)))
        - (x₀ * Real.exp (-(a * t)) + b * s₂ * t * Real.exp (-(a * t)))
          = b * (s₁ - s₂) * t * Real.exp (-(a * t)) ∧
      b * (s₁ - s₂) * t * Real.exp (-(a * t)) ≠ 0) := by
  have he : HasDerivAt (fun τ : ℝ => Real.exp (-(a * τ))) (-a * Real.exp (-(a * t))) t := by
    have h1 : HasDerivAt (fun τ : ℝ => -(a * τ)) (-a) t := by
      have h := (hasDerivAt_id t).const_mul (-a)
      simp only [mul_one] at h
      convert h using 1
      funext τ
      simp
    have h2 := h1.exp
    convert h2 using 1
    ring
  refine ⟨?_, ?_, by simp, ?_⟩
  · convert he.const_mul s₀ using 1
    ring
  · have h3 : HasDerivAt (fun τ : ℝ => b * s₀ * τ) (b * s₀) t := by
      simpa using (hasDerivAt_id t).const_mul (b * s₀)
    convert (he.const_mul x₀).add (h3.mul he) using 1
    ring
  · intro s₁ s₂ hb hs ht
    refine ⟨by ring, ?_⟩
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hb (sub_ne_zero.mpr hs)) ht) (Real.exp_pos _).ne'

/-- I.17.T01, the exchange of acting and forming the whole: for a finite family of elements
`x i` with weights `w i`, acting on the elements with `f` and then forming the whole equals
forming the whole and then acting with the induced action. -/
theorem whole_of_acted_elements {α β ι : Type*} (f : α → β) (s : Finset ι) (x : ι → α)
    (w : ι → ℝ) :
    ∑ i ∈ s, Finsupp.single (f (x i)) (w i)
      = Finsupp.mapDomain f (∑ i ∈ s, Finsupp.single (x i) (w i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      ih]

/-! ## I.09.T02 (2), (3); I.11.T04 -/

section Model

open Matrix

/-- I.09.T02 (2), the sign of the root and the inversion of the readings: for a positive
semidefinite aggregate `R ≠ 0`, with `r = √(Tr R²)`, `Q = R / r`, `s = ln (r / r⋆)` and `x` the
traceless part of `Q`, one has `r > 0`, `Tr x = 0`, `Tr x² ≤ 1`, the central part of `Q` is the
non-negative root `√((1 − Tr x²)/n)`, and `R = r⋆ eˢ (x + √((1 − Tr x²)/n) · 1)`. -/
theorem model_readings_inverted {n : ℕ} (hn : 0 < n) (R : Matrix (Fin n) (Fin n) ℝ)
    (hR : R.PosSemidef) (hR0 : R ≠ 0) (rstar : ℝ) (hrs : 0 < rstar) :
    let r := Real.sqrt ((R * R).trace)
    let Q := (1 / r) • R
    let x := Q - (Q.trace / n) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let s := Real.log (r / rstar)
    0 < r ∧ x.trace = 0 ∧ (x * x).trace ≤ 1 ∧
      Q.trace / n = Real.sqrt ((1 - (x * x).trace) / n) ∧
      R = (rstar * Real.exp s) • (x + Real.sqrt ((1 - (x * x).trace) / n) • 1) := by
  intro r Q x s
  have hrdef : r = Real.sqrt ((R * R).trace) := rfl
  have hQdef : Q = (1 / r) • R := rfl
  have hxdef : x = Q - (Q.trace / n) • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl
  have hsdef : s = Real.log (r / rstar) := rfl
  clear_value x s Q r
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsym : ∀ i j, R j i = R i j := by
    intro i j
    have := congrFun (congrFun hR.isHermitian i) j
    simpa [Matrix.conjTranspose_apply] using this
  have htr : (R * R).trace = ∑ i, ∑ j, R i j ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsym i j]; ring
  have hpos : 0 < (R * R).trace := by
    rw [htr]
    obtain ⟨i, j, hij⟩ : ∃ i j, R i j ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_not] at hcon
      exact hR0 (by ext i j; exact hcon i j)
    have h1 : 0 < ∑ j', R i j' ^ 2 :=
      Finset.sum_pos' (fun j' _ => sq_nonneg _) ⟨j, Finset.mem_univ j, by positivity⟩
    exact Finset.sum_pos' (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _)
      ⟨i, Finset.mem_univ i, h1⟩
  have hr : 0 < r := by rw [hrdef]; exact Real.sqrt_pos.mpr hpos
  have hrr : r * r = (R * R).trace := by rw [hrdef]; exact Real.mul_self_sqrt hpos.le
  have hQQ : (Q * Q).trace = 1 := by
    rw [hQdef]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← hrr]
    field_simp
  have hQtr : 0 ≤ Q.trace := by
    rw [hQdef, Matrix.trace_smul, smul_eq_mul]
    exact mul_nonneg (by positivity) hR.trace_nonneg
  set c := Q.trace / n with hc
  have hc0 : 0 ≤ c := div_nonneg hQtr (by positivity)
  have hQc : Q.trace = n * c := by rw [hc]; field_simp
  have hxtr : x.trace = 0 := by
    rw [hxdef, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, hQc]
    ring
  have hxx : (x * x).trace = 1 - n * c ^ 2 := by
    have e : x * x = Q * Q - (2 * c) • Q + (c ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [hxdef]
      simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, smul_smul]
      rw [two_mul, add_smul, sq]
      abel
    rw [e, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hQQ,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul, hQc]
    ring
  have hroot : c = Real.sqrt ((1 - (x * x).trace) / n) := by
    rw [hxx]
    have : (1 - (1 - (n : ℝ) * c ^ 2)) / n = c ^ 2 := by field_simp; ring
    rw [this, Real.sqrt_sq hc0]
  refine ⟨hr, hxtr, ?_, hroot, ?_⟩
  · rw [hxx]
    nlinarith [sq_nonneg c, (by positivity : (0 : ℝ) < n)]
  · rw [← hroot]
    have hs : rstar * Real.exp s = r := by
      rw [hsdef, Real.exp_log (div_pos hr hrs)]
      field_simp
    rw [hs, hxdef, sub_add_cancel, hQdef, smul_smul, mul_one_div_cancel hr.ne', one_smul]

/-- I.09.T02 (2), the example: for `n = 2` and `x = diag(0.6, −0.6)`, `x` is traceless with
`Tr x² ≤ 1`, and `Q(x)` is not positive semidefinite: its quadratic form is negative on the
second basis vector. -/
theorem model_reading_not_positive :
    let x : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 5, 0; 0, -(3 / 5)]
    let c := Real.sqrt ((1 - (x * x).trace) / (2 : ℕ))
    x.trace = 0 ∧ (x * x).trace ≤ 1 ∧
      (![0, 1] : Fin 2 → ℝ) ⬝ᵥ ((x + c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![0, 1]) < 0 := by
  intro x c
  have htr : (x * x).trace = 18 / 25 := by
    simp [x, Matrix.trace, Fin.sum_univ_two]; norm_num
  have hc : c < 3 / 5 := by
    simp only [c]
    rw [htr, Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨by simp [x, Matrix.trace, Fin.sum_univ_two], by rw [htr]; norm_num, ?_⟩
  simp [x, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply]
  linarith

/-- I.09.T02 (3), the scale acts alone: multiplying every local vector by `e^{u/2}` multiplies
the aggregate by `eᵘ`, multiplies `r = √(Tr R²)` by `eᵘ`, leaves `Q = R / r` unchanged and, for
`R ≠ 0`, adds `u` to `s = ln (r / r⋆)`. -/
theorem scale_acts_alone {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) (u rstar : ℝ) (hrs : 0 < rstar)
    (hr : 0 < ((V * Vᵀ) * (V * Vᵀ)).trace) :
    let R := V * Vᵀ
    let R' := (Real.exp (u / 2) • V) * (Real.exp (u / 2) • V)ᵀ
    let r := Real.sqrt ((R * R).trace)
    let r' := Real.sqrt ((R' * R').trace)
    R' = Real.exp u • R ∧ r' = Real.exp u * r ∧ (1 / r') • R' = (1 / r) • R ∧
      Real.log (r' / rstar) = Real.log (r / rstar) + u := by
  intro R R' r r'
  have he : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  have hR' : R' = Real.exp u • R := by
    simp only [R', R, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he]
  have hrpos : 0 < r := Real.sqrt_pos.mpr hr
  have hr' : r' = Real.exp u * r := by
    simp only [r', r]
    rw [hR']
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Real.exp_pos u).le]
  refine ⟨hR', hr', ?_, ?_⟩
  · rw [hr', hR', smul_smul]
    congr 1
    field_simp
  · rw [hr', mul_div_assoc, Real.log_mul (Real.exp_pos u).ne' (div_pos hrpos hrs).ne',
      Real.log_exp]
    ring

/-- I.11.T04, the positivity of the interpolated metric, vector by vector: for two symmetric
matrices `q₁`, `q₂` with positive quadratic forms and `s₁ ≠ s₂`, the interpolation
`g = (1 − w) q₁ + w q₂` with the weight `w(s)` of the proof is symmetric, has a positive quadratic
form at every `s`, and equals `q₁` at `s₁` and `q₂` at `s₂`. -/
theorem interpolated_metric_positive {n : ℕ} (q₁ q₂ : Matrix (Fin n) (Fin n) ℝ)
    (hs₁ : q₁ᵀ = q₁) (hs₂ : q₂ᵀ = q₂)
    (h₁ : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (q₁ *ᵥ v))
    (h₂ : ∀ v : Fin n → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (q₂ *ᵥ v)) (s₁ s₂ : ℝ) (h : s₁ ≠ s₂) :
    let w : ℝ → ℝ := fun s => (s - s₁) ^ 2 / ((s - s₁) ^ 2 + (s - s₂) ^ 2)
    let g : ℝ → Matrix (Fin n) (Fin n) ℝ := fun s => (1 - w s) • q₁ + w s • q₂
    (∀ s, (g s)ᵀ = g s) ∧ (∀ s (v : Fin n → ℝ), v ≠ 0 → 0 < v ⬝ᵥ (g s *ᵥ v)) ∧
      g s₁ = q₁ ∧ g s₂ = q₂ := by
  intro w g
  have hw := fun s => AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.interpolation_weight
    s s₁ s₂ h
  refine ⟨fun s => ?_, fun s v hv => ?_, ?_, ?_⟩
  · simp only [g, Matrix.transpose_add, Matrix.transpose_smul, hs₁, hs₂]
  · have e : v ⬝ᵥ (g s *ᵥ v) = (1 - w s) * (v ⬝ᵥ (q₁ *ᵥ v)) + w s * (v ⬝ᵥ (q₂ *ᵥ v)) := by
      simp only [g, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    rw [e]
    exact AbstractPhysics.SpacetimeAndScaleGeometry.Derivation.interpolation_positive (w s) _ _
      (hw s).2.1 (hw s).2.2.1 (h₁ v hv) (h₂ v hv)
  · have : w s₁ = 0 := (hw s₁).2.2.2.1
    simp only [g, this, sub_zero, one_smul, zero_smul, add_zero]
  · have : w s₂ = 1 := (hw s₂).2.2.2.2
    simp only [g, this, sub_self, one_smul, zero_smul, zero_add]

end Model

/-! ## I.20.T02 (1) -/

/-- I.20.T02 (1) on a general interval with a general base parameter: a function differentiable
on a convex set `s` of the line vanishes on `s` exactly when it vanishes at one parameter `t₀` of
`s` and its derivative within `s` vanishes at every parameter of `s`. -/
theorem reading_stays_zero_on_interval (s : Set ℝ) (hs : Convex ℝ s) (f : ℝ → ℝ)
    (hf : DifferentiableOn ℝ f s) (t₀ : ℝ) (ht₀ : t₀ ∈ s) :
    (∀ t ∈ s, f t = 0) ↔ (f t₀ = 0 ∧ ∀ t ∈ s, derivWithin f s t = 0) := by
  constructor
  · intro h
    refine ⟨h t₀ ht₀, fun t ht => ?_⟩
    rw [derivWithin_congr (f := fun _ => (0 : ℝ)) (fun y hy => h y hy) (h t ht)]
    exact congrFun (derivWithin_const s (0 : ℝ)) t
  · rintro ⟨h0, hd⟩ t ht
    have hb := hs.norm_image_sub_le_of_norm_derivWithin_le (C := 0) hf
      (fun x hx => by rw [hd x hx, norm_zero]) ht₀ ht
    rw [zero_mul, norm_le_zero_iff, h0, sub_zero] at hb
    exact hb

/-- I.20.T02 (1), the two negative clauses. The condition at one parameter alone is not
sufficient: the identity vanishes at `0` and not at `1`. On a set of parameters that is not an
interval the statement fails: the function equal to `0` on `(0, 1)` and to `1` on `(2, 3)` has
the derivative zero at every point of the union, vanishes at `1/2` and not at `5/2`. -/
theorem reading_zero_negative_clauses :
    ((fun t : ℝ => t) 0 = 0 ∧ (fun t : ℝ => t) 1 ≠ 0) ∧
    ((∀ t ∈ Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 2 3,
        HasDerivAt (Set.indicator (Set.Ioo (2 : ℝ) 3) fun _ => (1 : ℝ)) 0 t) ∧
      Set.indicator (Set.Ioo (2 : ℝ) 3) (fun _ => (1 : ℝ)) (1 / 2) = 0 ∧
      Set.indicator (Set.Ioo (2 : ℝ) 3) (fun _ => (1 : ℝ)) (5 / 2) = 1) := by
  refine ⟨⟨rfl, one_ne_zero⟩, ?_, ?_, ?_⟩
  · rintro t (ht | ht)
    · have hev : Set.indicator (Set.Ioo (2 : ℝ) 3) (fun _ => (1 : ℝ)) =ᶠ[nhds t] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
        rw [Set.indicator_of_notMem]
        intro h2
        linarith [hy.2, h2.1]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have hev : Set.indicator (Set.Ioo (2 : ℝ) 3) (fun _ => (1 : ℝ)) =ᶠ[nhds t] fun _ => 1 := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
        rw [Set.indicator_of_mem hy]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  · rw [Set.indicator_of_notMem]
    intro h
    norm_num at h
  · rw [Set.indicator_of_mem]
    constructor <;> norm_num

/-! ## I.04.T01 (2), (3) -/

/-- I.04.T01 (2), the two set equalities: for a map `σ` that preserves a set `S` in both
directions, the preimage of `S` is `S`, and the image of `S` is `S` if `σ` is onto. -/
theorem preserving_map_set_equalities {G : Type*} (S : Set G) (σ : G → G)
    (h : ∀ g, g ∈ S ↔ σ g ∈ S) :
    σ ⁻¹' S = S ∧ (Function.Surjective σ → σ '' S = S) := by
  refine ⟨Set.ext fun g => (h g).symm, fun hσ => Set.ext fun g => ?_⟩
  constructor
  · rintro ⟨g', hg', rfl⟩
    exact (h g').mp hg'
  · intro hg
    obtain ⟨g', rfl⟩ := hσ g
    exact ⟨g', (h g').mpr hg, rfl⟩

/-- I.04.T01 (3): maps that preserve a family of relations in both directions are closed under
composition, the identity is one, and the inverse of a bijective one is one. So the invertible
preserving maps form a group. -/
theorem preserving_maps_closed {ι G : Type*} (R : ι → G → Prop) :
    (∀ i g, R i g ↔ R i (id g)) ∧
    (∀ σ τ : G → G, (∀ i g, R i g ↔ R i (σ g)) → (∀ i g, R i g ↔ R i (τ g)) →
      ∀ i g, R i g ↔ R i ((τ ∘ σ) g)) ∧
    (∀ σ : G ≃ G, (∀ i g, R i g ↔ R i (σ g)) → ∀ i g, R i g ↔ R i (σ.symm g)) := by
  refine ⟨fun _ _ => Iff.rfl, fun σ τ hσ hτ i g => (hσ i g).trans (hτ i (σ g)), fun σ hσ i g => ?_⟩
  have := hσ i (σ.symm g)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

/-- I.04.T01 (3), a preserving map need not be invertible: the map of `{0, 1, 2, 3}` sending
`0, 1` to `0` and `2, 3` to `2` preserves `{0, 1}` in both directions and is not injective. -/
theorem preserving_map_not_invertible :
    let σ : Fin 4 → Fin 4 := fun g => if g = 0 ∨ g = 1 then 0 else 2
    (∀ g : Fin 4, (g = 0 ∨ g = 1) ↔ (σ g = 0 ∨ σ g = 1)) ∧ ¬ Function.Injective σ := by
  intro σ
  refine ⟨by decide, fun h => ?_⟩
  have : (0 : Fin 4) = 1 := h (by decide)
  exact absurd this (by decide)

/-! ## I.14.T02 (1) -/

section CommutingProjections

variable {n ι κ K : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Field K]

/-- A matrix that commutes with `A = ∑ a i • P i`, the values `a i` pairwise distinct and the
`P i` mutually orthogonal projections that add to the identity, commutes with every `P i`. -/
theorem commutes_with_projections (P : ι → Matrix n n K) (a : ι → K) (ha : Function.Injective a)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0) (h1 : ∑ i, P i = 1)
    (M : Matrix n n K) (hM : (∑ i, a i • P i) * M = M * ∑ i, a i • P i) (i : ι) :
    P i * M = M * P i := by
  have hAP : ∀ k, (∑ i, a i • P i) * P k = a k • P k := by
    intro k
    rw [Finset.sum_mul, Finset.sum_eq_single k]
    · rw [Matrix.smul_mul, hP]; simp
    · intro j _ hjk
      rw [Matrix.smul_mul, hP]; simp [hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hPA : ∀ k, P k * (∑ i, a i • P i) = a k • P k := by
    intro k
    rw [Finset.mul_sum, Finset.sum_eq_single k]
    · rw [Matrix.mul_smul, hP]; simp
    · intro j _ hjk
      rw [Matrix.mul_smul, hP]; simp [Ne.symm hjk]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hoff : ∀ j k, j ≠ k → P j * M * P k = 0 := by
    intro j k hjk
    have e1 : a j • (P j * M * P k) = a k • (P j * M * P k) := by
      calc a j • (P j * M * P k) = (a j • P j) * M * P k := by
            rw [Matrix.smul_mul, Matrix.smul_mul]
        _ = P j * ((∑ i, a i • P i) * M) * P k := by rw [← hPA j]; simp only [Matrix.mul_assoc]
        _ = P j * M * ((∑ i, a i • P i) * P k) := by rw [hM]; simp only [Matrix.mul_assoc]
        _ = a k • (P j * M * P k) := by rw [hAP k, Matrix.mul_smul]
    have e2 : (a j - a k) • (P j * M * P k) = 0 := by rw [sub_smul, e1, sub_self]
    rcases smul_eq_zero.mp e2 with h | h
    · exact absurd (ha (sub_eq_zero.mp h)) hjk
    · exact h
  have hl : P i * M = P i * M * P i := by
    calc P i * M = P i * M * ∑ k, P k := by rw [h1, Matrix.mul_one]
      _ = ∑ k, P i * M * P k := by rw [Finset.mul_sum]
      _ = P i * M * P i := by
          rw [Finset.sum_eq_single i]
          · intro k _ hki; exact hoff i k (Ne.symm hki)
          · intro h; exact absurd (Finset.mem_univ i) h
  have hr : M * P i = P i * M * P i := by
    calc M * P i = (∑ k, P k) * (M * P i) := by rw [h1, Matrix.one_mul]
      _ = ∑ k, P k * M * P i := by rw [Finset.sum_mul]; simp only [Matrix.mul_assoc]
      _ = P i * M * P i := by
          rw [Finset.sum_eq_single i]
          · intro k _ hki; exact hoff k i hki
          · intro h; exact absurd (Finset.mem_univ i) h
  rw [hl, hr]

/-- I.14.T02 (1): for `A = ∑ a i • P i` and `B = ∑ b j • Q j`, with the `a i` pairwise distinct,
the `b j` pairwise distinct, and each family consisting of mutually orthogonal projections that
add to the identity, every `P i` commutes with every `Q j` exactly when `A` and `B` commute. -/
theorem projections_commute_iff_operators_commute (P : ι → Matrix n n K) (Q : κ → Matrix n n K)
    (a : ι → K) (b : κ → K) (ha : Function.Injective a) (hb : Function.Injective b)
    (hP : ∀ i i', P i * P i' = if i = i' then P i else 0) (hP1 : ∑ i, P i = 1)
    (hQ : ∀ j j', Q j * Q j' = if j = j' then Q j else 0) (hQ1 : ∑ j, Q j = 1) :
    (∀ i j, P i * Q j = Q j * P i) ↔
      (∑ i, a i • P i) * (∑ j, b j • Q j) = (∑ j, b j • Q j) * ∑ i, a i • P i := by
  constructor
  · intro h
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, h i j, smul_comm]
  · intro h i j
    have h1 : ∀ i, P i * (∑ j, b j • Q j) = (∑ j, b j • Q j) * P i := fun i =>
      commutes_with_projections P a ha hP hP1 _ h i
    exact (commutes_with_projections Q b hb hQ hQ1 (P i) (h1 i).symm j).symm

end CommutingProjections

/-! ## I.12.C03, I.12.C04, I.12.C05 -/

/-- I.12.C03 in the cross-multiplied form, which includes the frequency zero: with
`dt₂ = dt₁ (cosh η + (n·u / c) sinh η)` and `ω₂ = ω₁ cosh η + c (n·k) sinh η` for the direction
of comparison `n`, and `η ≠ 0`, `dt₁ ≠ 0`, the relation `ω₁ dt₂ = ω₂ dt₁` holds for every
direction exactly when `k = ω₁ u / c²`. -/
theorem matching_cross_multiplied (η c ω dt : ℝ) (k u : Fin 3 → ℝ) (hη : η ≠ 0) (hc : c ≠ 0)
    (hdt : dt ≠ 0) :
    (∀ n : Fin 3 → ℝ, ω * (dt * (Real.cosh η + (n ⬝ᵥ u) / c * Real.sinh η))
        = (ω * Real.cosh η + c * (n ⬝ᵥ k) * Real.sinh η) * dt) ↔ k = (ω / c ^ 2) • u := by
  have hs : Real.sinh η ≠ 0 := fun h => hη (Real.sinh_eq_zero.mp h)
  have key : ∀ n : Fin 3 → ℝ, ω * (dt * (Real.cosh η + (n ⬝ᵥ u) / c * Real.sinh η))
      - (ω * Real.cosh η + c * (n ⬝ᵥ k) * Real.sinh η) * dt
        = dt * Real.sinh η / c * (n ⬝ᵥ (ω • u - c ^ 2 • k)) := by
    intro n
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  constructor
  · intro h
    have h0 := key (ω • u - c ^ 2 • k)
    rw [h _, sub_self] at h0
    have h1 : (ω • u - c ^ 2 • k) ⬝ᵥ (ω • u - c ^ 2 • k) = 0 := by
      have hne : dt * Real.sinh η / c ≠ 0 := div_ne_zero (mul_ne_zero hdt hs) hc
      rcases mul_eq_zero.mp h0.symm with h2 | h2
      · exact absurd h2 hne
      · exact h2
    have h2 : ω • u - c ^ 2 • k = 0 := dotProduct_self_eq_zero.mp h1
    have h3 : c ^ 2 • k = ω • u := (sub_eq_zero.mp h2).symm
    rw [div_eq_inv_mul, mul_smul, ← h3, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hc), one_smul]
  · intro h n
    have h0 := key n
    have h1 : ω • u - c ^ 2 • k = 0 := by
      rw [h, smul_smul, mul_div_cancel₀ _ (pow_ne_zero 2 hc), sub_self]
    rw [h1, dotProduct_zero, mul_zero] at h0
    exact sub_eq_zero.mp h0

/-- I.12.C04, "a vanishing gradient gives a locally constant function": a function that is
differentiable on an open set, with derivative zero there, is constant near each point of the
set. -/
theorem zero_gradient_locally_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (hU : IsOpen U) (f : E → ℝ) (hf : DifferentiableOn ℝ f U)
    (h0 : ∀ x ∈ U, fderiv ℝ f x = 0) (x : E) (hx : x ∈ U) : ∀ᶠ y in nhds x, f y = f x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  refine (convex_ball x ε).is_const_of_fderivWithin_eq_zero (hf.mono hball) (fun z hz => ?_) hy
    (Metric.mem_ball_self hε)
  rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
  exact h0 z (hball hz)

/-- I.12.C05, "`g(u, a) = 0`, from the normalization": for a symmetric form `g` with values in a
ring of functions in which two is invertible, and a derivation `D` that kills the constant `−1`
and is compatible with `g` along `u`, `D (g(u, u)) = g(a, u) + g(u, a)` with `a` the acceleration
of `u`, the normalization `g(u, u) = −1` gives `g(u, a) = 0`. -/
theorem normalized_velocity_orthogonal {F V : Type*} [CommRing F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (g : V →ₗ[F] V →ₗ[F] F) (hsym : ∀ x y, g x y = g y x)
    (D : F → F) (hD : D (-1) = 0) (u a : V) (hcompat : D (g u u) = g a u + g u a)
    (hu : g u u = -1) : g u a = 0 := by
  rw [hu, hD, hsym a u, ← two_mul] at hcompat
  have := congrArg (fun z => ⅟(2 : F) * z) hcompat
  simpa using this.symm

/-! ## I.03.P01, I.17.T02, I.18.T03: a law on a convex set of values -/

/-- I.03.P01 for a law on a convex set of values (and with it I.17.T02, I.18.T03): a change of
values `F` commutes with the weighted mean for all finite families of values of a convex set `S`
of the line and all positive weights exactly when `F` is affine on `S`. -/
theorem mean_commutes_on_convex_iff_affine (S : Set ℝ) (hS : Convex ℝ S) (F : ℝ → ℝ) :
    (∀ (ι : Type) (s : Finset ι) (w x : ι → ℝ), s.Nonempty → (∀ i ∈ s, 0 < w i) →
        (∀ i ∈ s, x i ∈ S) →
        F ((∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i) = (∑ i ∈ s, w i * F (x i)) / ∑ i ∈ s, w i)
      ↔ ∃ α β : ℝ, ∀ x ∈ S, F x = α + β * x := by
  constructor
  · intro h
    have pair : ∀ x ∈ S, ∀ y ∈ S, ∀ p q : ℝ, 0 < p → 0 < q →
        (q + p) * F ((q * y + p * x) / (q + p)) = q * F y + p * F x := by
      intro x hx y hy p q hp hq
      have := h Bool Finset.univ (fun b => if b then q else p) (fun b => if b then y else x)
        Finset.univ_nonempty (fun b _ => by cases b <;> simpa)
        (fun b _ => by cases b <;> simpa)
      simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at this
      rw [this]
      have hne : q + p ≠ 0 := by positivity
      field_simp
    by_cases hex : ∃ x₀ ∈ S, ∃ x₁ ∈ S, x₀ < x₁
    · obtain ⟨x₀, h₀, x₁, h₁, hlt⟩ := hex
      have hne : x₁ - x₀ ≠ 0 := by linarith
      refine ⟨F x₀ - (F x₁ - F x₀) / (x₁ - x₀) * x₀, (F x₁ - F x₀) / (x₁ - x₀), fun x hx => ?_⟩
      have hG : F x * (x₁ - x₀) = F x₀ * (x₁ - x₀) + (F x₁ - F x₀) * (x - x₀) := by
        rcases lt_trichotomy x x₀ with hc | hc | hc
        · have e := pair x hx x₁ h₁ (x₁ - x₀) (x₀ - x) (by linarith) (by linarith)
          have e2 : ((x₀ - x) * x₁ + (x₁ - x₀) * x) / (x₀ - x + (x₁ - x₀)) = x₀ := by
            rw [div_eq_iff (by linarith)]; ring
          rw [e2] at e
          linarith
        · rw [hc]; ring
        · rcases lt_trichotomy x x₁ with hd | hd | hd
          · have e := pair x₀ h₀ x₁ h₁ (x₁ - x) (x - x₀) (by linarith) (by linarith)
            have e2 : ((x - x₀) * x₁ + (x₁ - x) * x₀) / (x - x₀ + (x₁ - x)) = x := by
              rw [div_eq_iff (by linarith)]; ring
            rw [e2] at e
            linarith
          · rw [hd]; ring
          · have e := pair x₀ h₀ x hx (x - x₁) (x₁ - x₀) (by linarith) (by linarith)
            have e2 : ((x₁ - x₀) * x + (x - x₁) * x₀) / (x₁ - x₀ + (x - x₁)) = x₁ := by
              rw [div_eq_iff (by linarith)]; ring
            rw [e2] at e
            linarith
      have hFx : F x = F x₀ + (F x₁ - F x₀) * (x - x₀) / (x₁ - x₀) := by
        have hq : (F x₁ - F x₀) * (x - x₀) / (x₁ - x₀) = F x - F x₀ := by
          rw [div_eq_iff hne]; linarith
        linarith
      rw [hFx]
      field_simp
      ring
    · rcases S.eq_empty_or_nonempty with he | ⟨x₀, h₀⟩
      · exact ⟨0, 0, fun x hx => by rw [he] at hx; exact hx.elim⟩
      · refine ⟨F x₀, 0, fun x hx => ?_⟩
        have hx0 : x = x₀ := by
          rcases lt_trichotomy x x₀ with hc | hc | hc
          · exact absurd ⟨x, hx, x₀, h₀, hc⟩ hex
          · exact hc
          · exact absurd ⟨x₀, h₀, x, hx, hc⟩ hex
        rw [hx0]; ring
  · rintro ⟨α, β, hF⟩ ι s w x hs hw hx
    have hW : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs
    have hmem : (∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i ∈ S := by
      have := hS.sum_mem (t := s) (w := fun i => w i / ∑ j ∈ s, w j) (z := x)
        (fun i hi => div_nonneg (hw i hi).le hW.le)
        (by rw [← Finset.sum_div, div_self hW.ne']) hx
      have e : ∑ i ∈ s, (w i / ∑ j ∈ s, w j) • x i = (∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_eq_mul]; ring
      rwa [e] at this
    rw [hF _ hmem]
    have e : ∑ i ∈ s, w i * F (x i) = α * ∑ i ∈ s, w i + β * ∑ i ∈ s, w i * x i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hF _ (hx i hi)]; ring
    rw [e]
    field_simp

/-! ## I.21.T04: the image -/

/-- I.21.T04, the image of `D`, first half: the value of `D` on a family of exponents on a finite
set of primes is the logarithm of the positive rational with these exponents. -/
theorem coordinate_map_value (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℕ → ℤ) :
    (0 : ℚ) < ∏ p ∈ s, (p : ℚ) ^ (n p) ∧
      ∑ p ∈ s, (n p : ℝ) * Real.log p = Real.log ((∏ p ∈ s, (p : ℚ) ^ (n p) : ℚ) : ℝ) := by
  have hpos : ∀ p ∈ s, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hs p hp).pos
  refine ⟨Finset.prod_pos fun p hp => zpow_pos (by exact_mod_cast (hs p hp).pos) _, ?_⟩
  push_cast
  rw [Real.log_prod (fun p hp => (zpow_pos (hpos p hp) _).ne')]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Real.log_zpow]

/-- I.21.T04, the image of `D`, second half: the logarithm of every positive rational is the
value of `D` on a family of integer exponents on a finite set of primes. With
`coordinate_map_value`, the image of `D` is the set of the logarithms of the positive
rationals. -/
theorem coordinate_map_onto_log_rationals (q : ℚ) (hq : 0 < q) :
    ∃ (s : Finset ℕ) (n : ℕ → ℤ), (∀ p ∈ s, p.Prime) ∧
      ∑ p ∈ s, (n p : ℝ) * Real.log p = Real.log (q : ℝ) := by
  have hnat : ∀ (m : ℕ) (t : Finset ℕ), m.primeFactors ⊆ t →
      Real.log m = ∑ p ∈ t, (m.factorization p : ℝ) * Real.log p := by
    intro m t ht
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    refine Finset.sum_subset ht fun p _ hp => ?_
    have : m.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
    rw [this]; simp
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  refine ⟨q.num.natAbs.primeFactors ∪ q.den.primeFactors,
    fun p => (q.num.natAbs.factorization p : ℤ) - (q.den.factorization p : ℤ), ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors h
  · have hq' : (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
      have h1 : ((q.num.natAbs : ℤ) : ℝ) = (q.num : ℝ) := by
        rw [Int.natAbs_of_nonneg hnum.le]
      have h2 : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
        exact_mod_cast (Rat.num_div_den q).symm
      rw [h2, ← h1, Int.cast_natCast]
    have hn0 : (q.num.natAbs : ℝ) ≠ 0 := by
      have : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum.ne'
      exact_mod_cast this
    have hd0 : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
    rw [hq', Real.log_div hn0 hd0, hnat _ _ Finset.subset_union_left,
      hnat _ _ Finset.subset_union_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    push_cast
    ring

/-! ## I.14.T04: weights of sets -/

section Weights

open MeasureTheory

/-- I.14.T04, the weights of sets: for a function `ψ` on the line with `|ψ|²` integrable and
`∫ |ψ|² = 1`, the weight `∫_B |ψ|²` of a measurable set is additive over disjoint sets, is one
for the whole line, and is zero for every single value. -/
theorem weights_of_sets (ψ : ℝ → ℂ) (hint : Integrable (fun x => ‖ψ x‖ ^ 2))
    (hunit : ∫ x, ‖ψ x‖ ^ 2 = 1) :
    (∀ B C : Set ℝ, MeasurableSet C → Disjoint B C →
      ∫ x in B ∪ C, ‖ψ x‖ ^ 2 = (∫ x in B, ‖ψ x‖ ^ 2) + ∫ x in C, ‖ψ x‖ ^ 2) ∧
    (∫ x in Set.univ, ‖ψ x‖ ^ 2 = 1) ∧
    (∀ q : ℝ, ∫ x in ({q} : Set ℝ), ‖ψ x‖ ^ 2 = 0) := by
  refine ⟨fun B C hC hd => ?_, ?_, fun q => ?_⟩
  · exact setIntegral_union hd hC hint.integrableOn hint.integrableOn
  · rw [setIntegral_univ, hunit]
  · exact setIntegral_measure_zero _ (by simp)

end Weights

/-! ## I.09.P01, I.12.C01 (3), I.10.P01 -/

section TwoComponents

open Matrix

/-- I.09.P01, the eigenvalues for two components: for the traceless symmetric `x` with the
entries `a`, `b`, `b`, `−a`, with `|x|² = Tr x² = 2 (a² + b²) ≤ 1` and `w = √(1 − |x|²)`, the
characteristic determinant of `Q(x) = x + √((1 − |x|²)/2) · 1` is
`(λ − (w + |x|)/√2) (λ − (w − |x|)/√2)`: the eigenvalues of `Q(x)` are `(w ± |x|)/√2`. -/
theorem model_eigenvalues_two (a b : ℝ) (h : 2 * (a ^ 2 + b ^ 2) ≤ 1) :
    let x : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; b, -a]
    let nx := Real.sqrt ((x * x).trace)
    let w := Real.sqrt (1 - (x * x).trace)
    (x * x).trace = 2 * (a ^ 2 + b ^ 2) ∧
    ∀ l : ℝ, (x + Real.sqrt ((1 - (x * x).trace) / (2 : ℕ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det
      = (l - (w + nx) / Real.sqrt 2) * (l - (w - nx) / Real.sqrt 2) := by
  intro x nx w
  have htr : (x * x).trace = 2 * (a ^ 2 + b ^ 2) := by
    simp [x, Matrix.trace, Fin.sum_univ_two]; ring
  refine ⟨htr, fun l => ?_⟩
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h20 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hnx : nx * nx = 2 * (a ^ 2 + b ^ 2) := by
    simp only [nx]; rw [htr]; exact Real.mul_self_sqrt (by positivity)
  have hc : Real.sqrt ((1 - (x * x).trace) / (2 : ℕ)) = w / Real.sqrt 2 := by
    simp only [w]
    rw [Nat.cast_ofNat, Real.sqrt_div (by rw [htr]; linarith)]
  rw [hc]
  simp only [x, Matrix.det_fin_two, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_one, ne_eq, zero_ne_one,
    not_false_eq_true, Matrix.one_apply_ne, one_ne_zero, mul_zero, add_zero, sub_zero]
  field_simp
  nlinarith [hnx, h2]

end TwoComponents

/-- I.12.C01 (3), the assembly: a map with the entries `a`, `b`, `c`, `d` whose diagonal entries
are equal (reciprocity on the branch through the identity), whose determinant is one, and with
`b = K c` (closure) is the matrix with the rows `(a, K c)`, `(c, a)`, and `a² − K c² = 1`. -/
theorem collinear_member_form (a b c d K : ℝ) (hd : d = a) (hb : b = K * c)
    (hdet : (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ).det = 1) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) ℝ) = !![a, K * c; c, a] ∧ a ^ 2 - K * c ^ 2 = 1 := by
  subst hd hb
  refine ⟨rfl, ?_⟩
  rw [Matrix.det_fin_two_of] at hdet
  linarith

/-- I.10.P01, a decreasing change of coordinate: for a change of the coordinate of scale with
continuous derivative `φ' ≤ 0`, the integral against `√h ds` is unchanged, the reversal of the
orientation and the sign of `φ'` cancelling. -/
theorem scale_measure_invariant_decreasing (g h φ φ' : ℝ → ℝ) (a b : ℝ)
    (hφ : ∀ x ∈ Set.uIcc a b, HasDerivAt φ (φ' x) x) (hφ' : ContinuousOn φ' (Set.uIcc a b))
    (hneg : ∀ x ∈ Set.uIcc a b, φ' x ≤ 0) (hg : Continuous fun s => g s * Real.sqrt (h s)) :
    ∫ u in a..b, g (φ u) * Real.sqrt (h (φ u) * φ' u ^ 2)
      = ∫ s in φ b..φ a, g s * Real.sqrt (h s) := by
  have e : Set.EqOn (fun u => g (φ u) * Real.sqrt (h (φ u) * φ' u ^ 2))
      (fun u => -(((fun s => g s * Real.sqrt (h s)) ∘ φ) u * φ' u)) (Set.uIcc a b) := by
    intro u hu
    simp only [Function.comp_apply]
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonpos (hneg u hu)]
    ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_mul_deriv hφ hφ' hg, intervalIntegral.integral_symm, neg_neg]

/-! ## I.17.C01: summability for `D`, and the counterexample -/

/-- I.17.C01, the summability for `D`: for a diagonal mixture with non-negative weights for which
`∑ p (n + 1) (m + 1)` is finite, the series of `D`, with the factor `(n + 1) (m + 1)` and a phase
in each occupation, is summable. -/
theorem mixture_four_point_summable (p : ℕ × ℕ → ℝ) (hp : ∀ x, 0 ≤ p x)
    (h : Summable fun x : ℕ × ℕ => p x * ((x.1 + 1) * (x.2 + 1))) (θ : ℕ × ℕ → ℝ) :
    Summable fun x : ℕ × ℕ =>
      (p x : ℂ) * (((x.1 : ℂ) + 1) * ((x.2 : ℂ) + 1)) * Complex.exp (θ x * Complex.I) := by
  refine Summable.of_norm ?_
  convert h using 2 with x
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (hp x)]
  congr 1
  have : ((x.1 : ℂ) + 1) * ((x.2 : ℂ) + 1) = (((x.1 + 1) * (x.2 + 1) : ℕ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_natCast]; push_cast; ring

/-- I.17.C01, the counterexample: weights proportional to `j⁻³` on the occupations `n = m = j`
(written with `j + 1` for `j = 0, 1, …`) have a summable series of mean occupation,
`∑ (j + 1)⁻³ (j + 1)`, while the series for `D` at `θ = 0`, `∑ (j + 1)⁻³ (j + 1)²`, is not
summable. -/
theorem mixture_four_point_counterexample :
    Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 3 * ((j : ℝ) + 1)) ∧
      ¬ Summable (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 3 * (((j : ℝ) + 1) * ((j : ℝ) + 1))) := by
  constructor
  · have h1 : Summable (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ)) ^ 2) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
    convert h1 using 1
    funext j
    have : ((j : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp
  · intro h
    have h1 : Summable (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ))) := by
      convert h using 1
      funext j
      have : ((j : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h1)

/-! ## I.08.D03 -/

/-- I.08.D03, the chain rule behind the inertia at rest: if the wave number `k` of a packet
changes at the rate `F / a` and the rate of place is `v(k)` (the gradient of the branch), with the
derivative `H` at the wave number of the packet (the second derivative of the branch there), then
the rate of place changes at the rate `H (F / a)`. -/
theorem packet_acceleration {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E → E)
    (H : E →L[ℝ] E) (k : ℝ → E) (F : E) (a t : ℝ) (hv : HasFDerivAt v H (k t))
    (hk : HasDerivAt k (a⁻¹ • F) t) : HasDerivAt (fun s => v (k s)) (H (a⁻¹ • F)) t :=
  hv.comp_hasDerivAt t hk

/-- I.08.D03: a packet at rest, `k = 0`, on a branch whose second derivative at rest is the
multiple `ω''(0)` of the identity, is accelerated by `ω''(0) F / a`. -/
theorem packet_acceleration_at_rest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E → E) (c : ℝ) (k : ℝ → E) (F : E) (a t : ℝ) (hrest : k t = 0)
    (hv : HasFDerivAt v (c • ContinuousLinearMap.id ℝ E) 0) (hk : HasDerivAt k (a⁻¹ • F) t) :
    HasDerivAt (fun s => v (k s)) ((c / a) • F) t := by
  rw [← hrest] at hv
  have := packet_acceleration v _ k F a t hv hk
  convert this using 1
  simp [smul_smul, div_eq_mul_inv, mul_comm]

end PhaseOne.CoverageFoundations
