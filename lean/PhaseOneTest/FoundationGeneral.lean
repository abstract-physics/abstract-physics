import PhaseOne.FoundationGeneral

/-!
Tests of `PhaseOne.FoundationGeneral`, on small instances.
-/

namespace PhaseOneTest

open PhaseOne

/-- Halving where it is exact, then the predecessor where it exists: the composite at six is two. -/
theorem test_pcomp :
    pcomp (fun x : ℕ => if 0 < x then some (x - 1) else none) (fun x : ℕ => if x % 2 = 0 then some (x / 2) else none) 6
      = some 2 := by
  simp [pcomp]

theorem test_pcomp_assoc (h g f : ℕ → Option ℕ) : pcomp h (pcomp g f) = pcomp (pcomp h g) f :=
  pcomp_assoc h g f

theorem test_pcomp_isSome_iff (g f : ℕ → Option ℕ) :
    (pcomp g f 3).isSome ↔ ∃ y, f 3 = some y ∧ (g y).isSome :=
  pcomp_isSome_iff g f 3

theorem test_actions_need_not_commute :
    (fun x : ℕ => 2 * x) ∘ (fun x : ℕ => x + 1) ≠ (fun x : ℕ => x + 1) ∘ (fun x : ℕ => 2 * x) :=
  actions_need_not_commute

theorem test_operation_need_not_be_associative : ((5 : ℤ) - 3) - 1 ≠ 5 - (3 - 1) :=
  operation_need_not_be_associative

theorem test_local_actions_commute (G : Fin 3 → ℤ) :
    Function.update (Function.update G 0 (G 0 + 1)) 2 (2 * G 2)
      = Function.update (Function.update G 2 (2 * G 2)) 0 (G 0 + 1) :=
  local_actions_commute G 0 2 (by decide) (fun x => x + 1) (fun x => 2 * x)

theorem test_mean_not_associative : (((0 : ℚ) + 0) / 2 + 4) / 2 ≠ (0 + (0 + 4) / 2) / 2 :=
  mean_not_associative

/-- Three equal weights: the aggregate of 0, 0, 4 is 4/3 in either order. -/
theorem test_wagg_assoc : wagg (wagg (1, 0) (1, 0)) (1, 4) = wagg (1, 0) (wagg (1, 0) (1, 4)) :=
  wagg_assoc _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem test_wagg_value : wagg (wagg (1, 0) (1, 0)) (1, 4) = (3, 4 / 3) := by
  simp [wagg]
  norm_num

theorem test_wagg_comm : wagg (2, 1) (3, 5) = wagg (3, 5) (2, 1) :=
  wagg_comm _ _

/-- Doubling the argument and squaring the rule keeps the zero set. -/
theorem test_zero_set_invariant (z : ℤ) : (2 * z) ^ 2 = 0 ↔ z = 0 := by
  have := zero_set_invariant (fun z : ℤ => z) (fun z : ℤ => z ^ 2) (fun z => 2 * z) (fun r => (2 * r) ^ 2)
    (fun _ => rfl) (fun r => by simp) z
  simpa using this

theorem test_reading_stays_zero_iff (f : ℝ → ℝ) (hf : Differentiable ℝ f) (h0 : f 0 = 0)
    (hd : ∀ t, deriv f t = 0) : f 7 = 0 :=
  (reading_stays_zero_iff f hf).mpr ⟨h0, hd⟩ 7

theorem test_common_solutions_preserved (R : Fin 2 → ℤ → Prop) (h : ∀ i g, R i g ↔ R i (-g)) (g : ℤ) :
    (∀ i, R i g) ↔ ∀ i, R i (-g) :=
  common_solutions_preserved R (fun g => -g) h g

theorem test_propagator_of_frames (V : ℤ → Equiv.Perm (Fin 5)) (x : Fin 5) :
    propagatorOfFrames V 3 2 (propagatorOfFrames V 2 1 x) = propagatorOfFrames V 3 1 x :=
  propagator_of_frames V 1 2 3 x

theorem test_propagator_of_frames_id (V : ℤ → Equiv.Perm (Fin 5)) (x : Fin 5) :
    propagatorOfFrames V 4 4 x = x :=
  propagator_of_frames_id V 4 x

theorem test_propagator_inverse (U : ℤ → ℤ → ℚ → ℚ) (hid : ∀ a x, U a a x = x)
    (hc : ∀ a b c x, U c b (U b a x) = U c a x) (x : ℚ) : U 1 2 (U 2 1 x) = x :=
  propagator_inverse U hid hc 1 2 x

theorem test_propagator_factor (U : ℤ → ℤ → ℚ → ℚ) (hc : ∀ a b c x, U c b (U b a x) = U c a x) (x : ℚ) :
    U 5 3 x = U 5 0 (U 0 3 x) :=
  propagator_factor U hc 0 3 5 x

theorem test_constraint_transported (U : ℤ → ℤ → ℚ → ℚ) (C : ℤ → ℚ → Prop)
    (h : ∀ a b x, C a x → C b (U b a x)) (x : ℚ) (hx : C 0 x) : C 2 (U 2 1 (U 1 0 x)) :=
  constraint_transported U C h 0 1 2 x hx

theorem test_non_composable_example :
    (1 + ((2 : ℚ) - 1) ^ 2) * ((1 + ((1 : ℚ) - 0) ^ 2) * 1) ≠ (1 + ((2 : ℚ) - 0) ^ 2) * 1 :=
  non_composable_example

theorem test_generator_independent_of_start (Va Vai Vbi dVb : Matrix (Fin 2) (Fin 2) ℚ) (ha : Vai * Va = 1) :
    (dVb * Vai) * (Va * Vbi) = dVb * Vbi :=
  generator_independent_of_start Va Vai Vbi dVb ha

theorem test_agree_zero_iff (O₁ O₂ : ℕ → ℝ) (h : Agree O₁ O₂ id {0, 1} 0) : O₁ 1 = O₂ 1 :=
  (agree_zero_iff O₁ O₂ id {0, 1}).mp h 1 (by simp)

theorem test_agree_comp (O₁ O₂ O₃ : ℕ → ℝ) (D : Set ℕ) (h₁ : Agree O₁ O₂ id D (1 / 10))
    (h₂ : Agree O₂ O₃ id (id '' D) (2 / 10)) : Agree O₁ O₃ (id ∘ id) D (1 / 10 + 2 / 10) :=
  agree_comp O₁ O₂ O₃ id id D _ _ h₁ h₂

theorem test_agree_mono (O₁ O₂ : ℕ → ℝ) (h : Agree O₁ O₂ id {0, 1, 2} 1) : Agree O₁ O₂ id {1} 2 :=
  agree_mono O₁ O₂ id {0, 1, 2} {1} 1 2 (by simp) (by norm_num) h

/-- Doubling the calibration doubles the tolerance. -/
theorem test_agree_lipschitz (O₁ O₂ : ℕ → ℝ) (D : Set ℕ) (h : Agree O₁ O₂ id D 1)
    (hc : LipschitzWith 2 (fun x : ℝ => 2 * x)) :
    Agree ((fun x : ℝ => 2 * x) ∘ O₁) ((fun x : ℝ => 2 * x) ∘ O₂) id D (((2 : NNReal) : ℝ) * 1) :=
  agree_lipschitz O₁ O₂ id D 1 _ 2 hc h

theorem test_agree_observed (O₁ o₁ O₂ o₂ : ℕ → ℝ) (D : Set ℕ) (h : Agree O₁ O₂ id D 1)
    (e₁ : ∀ z ∈ D, dist (o₁ z) (O₁ z) ≤ 1 / 10) (e₂ : ∀ z ∈ D, dist (o₂ (id z)) (O₂ (id z)) ≤ 1 / 10) :
    Agree o₁ o₂ id D (1 + 2 * (1 / 10)) :=
  agree_observed O₁ o₁ O₂ o₂ id D 1 (1 / 10) h e₁ e₂

theorem test_agree_of_observed (O₁ o₁ O₂ o₂ : ℕ → ℝ) (D : Set ℕ) (h : Agree o₁ o₂ id D 1)
    (e₁ : ∀ z ∈ D, dist (o₁ z) (O₁ z) ≤ 1 / 10) (e₂ : ∀ z ∈ D, dist (o₂ (id z)) (O₂ (id z)) ≤ 1 / 10) :
    Agree O₁ O₂ id D (1 + 2 * (1 / 10)) :=
  agree_of_observed O₁ o₁ O₂ o₂ id D 1 (1 / 10) h e₁ e₂

/-- With `f t = |t| + 1`, which has no derivative at zero. -/
theorem test_composable_ratio (x : ℝ) :
    (|(2 : ℝ)| + 1) / (|(0 : ℝ)| + 1) * ((|(0 : ℝ)| + 1) / (|(-1 : ℝ)| + 1) * x) = (|(2 : ℝ)| + 1) / (|(-1 : ℝ)| + 1) * x :=
  composable_ratio (fun t => |t| + 1) (fun t => by positivity) (-1) 0 2 x

theorem test_tcomp_assoc (h : Bool → Option ℤ) (g : ℕ → Option Bool) (f : ℚ → Option ℕ) :
    tcomp h (tcomp g f) = tcomp (tcomp h g) f :=
  tcomp_assoc h g f

theorem test_tcomp_isSome_iff (g : ℕ → Option Bool) (f : ℚ → Option ℕ) :
    (tcomp g f 3).isSome ↔ ∃ y, f 3 = some y ∧ (g y).isSome :=
  tcomp_isSome_iff g f 3

theorem test_ordered_evolution_composes (v : ℤ × ℤ) :
    projEvolution 5 2 (projEvolution 2 0 v) = projEvolution 5 0 v :=
  ordered_evolution_composes 0 2 5 (by norm_num) (by norm_num) v

theorem test_ordered_evolution_not_injective :
    projEvolution 1 0 (0, 1) = projEvolution 1 0 (0, 2) ∧ ((0, 1) : ℤ × ℤ) ≠ (0, 2) :=
  ordered_evolution_not_injective

theorem test_index_fibre_exchange (τ : Equiv.Perm (Fin 3)) (g : Fin 3 → ℤ → ℤ) (G : Fin 3 → ℤ) :
    actIndex τ (actFibre g G) = actFibre (fun x => g (τ.symm x)) (actIndex τ G) :=
  index_fibre_exchange τ g G

theorem test_index_fibre_commute (τ : Equiv.Perm (Fin 3)) (G : Fin 3 → ℤ) :
    actIndex τ (actFibre (fun _ v => 2 * v) G) = actFibre (fun _ v => 2 * v) (actIndex τ G) :=
  index_fibre_commute τ (fun _ v => 2 * v) (fun _ => rfl) G

theorem test_index_fibre_need_not_commute :
    actIndex (Equiv.swap (0 : Fin 2) 1) (actFibre (fun x v => if x = 0 then v + 1 else v) (fun _ => (0 : ℤ)))
      ≠ actFibre (fun x v => if x = 0 then v + 1 else v) (actIndex (Equiv.swap (0 : Fin 2) 1) (fun _ => (0 : ℤ))) :=
  index_fibre_need_not_commute

theorem test_conserved_by_sum_not_by_parts :
    (∀ v : ℤ × ℤ, (v.2 + 0) + (0 + -v.2) = 0) ∧ ((1 : ℤ) + 0 ≠ 0) ∧ ((0 : ℤ) + -1 ≠ 0)
      ∧ (((1 : ℤ) + 0, (0 : ℤ) + -1) ≠ (0, 0)) :=
  conserved_by_sum_not_by_parts

theorem test_existence_without_closure : (∃ x : ℕ, x = 1) ∧ ¬ (∀ x : ℕ, x = 1 → x + 1 = 1) :=
  existence_without_closure

theorem test_agree_iff_sup (O₁ O₂ : ℕ → ℝ) (h : Agree O₁ O₂ id (({0, 1} : Finset ℕ) : Set ℕ) 1) :
    ({0, 1} : Finset ℕ).sup' (by simp) (fun z => dist (O₁ z) (O₂ (id z))) ≤ 1 :=
  (agree_iff_sup O₁ O₂ id {0, 1} (by simp) 1).mp h

theorem test_equivalence_gives_exact_agreement (O₁ O₂ : ℤ → ℝ) (hO : ∀ z, O₁ z = O₂ (Equiv.neg ℤ z))
    (T₁ T₂ : ℤ → ℤ) (hT : ∀ z, Equiv.neg ℤ (T₁ z) = T₂ (Equiv.neg ℤ z)) :
    Agree (O₁ ∘ T₁) (O₂ ∘ T₂) (Equiv.neg ℤ) Set.univ 0 :=
  (equivalence_gives_exact_agreement O₁ O₂ (Equiv.neg ℤ) T₁ T₂ hO hT Set.univ).2

theorem test_exact_agreement_without_equivalence : ¬ Function.Injective (fun _ : ℝ => (0 : ℝ)) :=
  exact_agreement_without_equivalence.2

theorem test_agree_says_nothing_outside :
    Agree (fun z : ℝ => z) (fun z : ℝ => 100 * z) id {0} 0 ∧ dist ((1 : ℝ)) (100 * 1) > 1 :=
  agree_says_nothing_outside

theorem test_localAct_comm (G : Fin 3 → ℤ) :
    localAct 2 (fun v => 2 * v) (localAct 0 (fun v => v + 1) G)
      = localAct 0 (fun v => v + 1) (localAct 2 (fun v => 2 * v) G) :=
  localAct_comm G 0 2 (by decide) _ _

/-- Parity as a cross-scale map: adding two descends to the identity. -/
theorem test_cross_scale_descends (g g' : ℤ) (hg : g % 2 = g' % 2) : (g + 2) % 2 = (g' + 2) % 2 :=
  cross_scale_descends (fun g : ℤ => g % 2) (fun g => g + 2) id (fun g => by simp) g g' hg

theorem test_agree_of_net (O₁ O₂ : ℝ → ℝ) (h₁ : LipschitzWith 1 O₁) (h₂ : LipschitzWith 2 O₂) (D D' : Set ℝ)
    (hnet : ∀ z ∈ D, ∃ z' ∈ D', dist z z' ≤ 1 / 10) (h : Agree O₁ O₂ id D' (1 / 100)) :
    Agree O₁ O₂ id D (1 / 100 + (((1 : NNReal) : ℝ) + ((2 : NNReal) : ℝ)) * (1 / 10)) :=
  agree_of_net O₁ O₂ 1 2 h₁ h₂ D D' _ _ hnet h

end PhaseOneTest
#print axioms PhaseOne.pcomp_assoc
#print axioms PhaseOne.pcomp_isSome_iff
#print axioms PhaseOne.tcomp_assoc
#print axioms PhaseOne.tcomp_isSome_iff
#print axioms PhaseOne.actions_need_not_commute
#print axioms PhaseOne.operation_need_not_be_associative
#print axioms PhaseOne.local_actions_commute
#print axioms PhaseOne.localAct_comm
#print axioms PhaseOne.cross_scale_descends
#print axioms PhaseOne.mean_not_associative
#print axioms PhaseOne.wagg_assoc
#print axioms PhaseOne.wagg_comm
#print axioms PhaseOne.zero_set_invariant
#print axioms PhaseOne.reading_stays_zero_iff
#print axioms PhaseOne.common_solutions_preserved
#print axioms PhaseOne.existence_without_closure
#print axioms PhaseOne.propagator_of_frames
#print axioms PhaseOne.propagator_of_frames_id
#print axioms PhaseOne.propagator_inverse
#print axioms PhaseOne.propagator_factor
#print axioms PhaseOne.ordered_evolution_composes
#print axioms PhaseOne.ordered_evolution_not_injective
#print axioms PhaseOne.constraint_transported
#print axioms PhaseOne.non_composable_example
#print axioms PhaseOne.composable_ratio
#print axioms PhaseOne.generator_independent_of_start
#print axioms PhaseOne.index_fibre_exchange
#print axioms PhaseOne.index_fibre_commute
#print axioms PhaseOne.index_fibre_need_not_commute
#print axioms PhaseOne.conserved_by_sum_not_by_parts
#print axioms PhaseOne.agree_zero_iff
#print axioms PhaseOne.agree_comp
#print axioms PhaseOne.agree_mono
#print axioms PhaseOne.agree_lipschitz
#print axioms PhaseOne.agree_observed
#print axioms PhaseOne.agree_of_observed
#print axioms PhaseOne.agree_iff_sup
#print axioms PhaseOne.equivalence_gives_exact_agreement
#print axioms PhaseOne.exact_agreement_without_equivalence
#print axioms PhaseOne.agree_of_net
#print axioms PhaseOne.agree_says_nothing_outside
