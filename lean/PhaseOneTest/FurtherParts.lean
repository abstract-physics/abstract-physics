import PhaseOne.FurtherParts

/-!
# Tests of the further parts of statements of Papers I and III

The declarations of `PhaseOne.FurtherParts` with parameters are used on concrete instances.
Not used here: `exact_agreement_no_bijection` and `axis_weights_do_not_fix_direction`, which are
closed; `dust_motion_iff`, `projection_vector_unit`, `frames_unique_up_to_right_factor`,
`propagator_is_ratio_of_frames`, `reduced_family_composes`, `partial_left_inverse_iff_injective`,
`free_fall_class`, `update_unique_of_states`, `normalized_update_repeats_excludes`,
`evolve_unevolve`, `heis_comp`, which are stated for general objects.
-/

namespace PhaseOneTest

open PhaseOne

/-- Doubling on the natural numbers is one to one, so it has a left inverse. -/
theorem test_left_inverse : ∃ S : ℕ → ℕ, ∀ x, S (2 * x) = x :=
  (left_inverse_iff_injective (fun x : ℕ => 2 * x)).mpr
    (fun a b h => by simpa using h)

theorem test_effect_weight (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (ρ * ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose * !![0, 1; 0, 0])).trace
      = (!![0, 1; 0, 0] * ρ * (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose).trace :=
  effect_weight_cyclic ρ _

theorem test_aggregate_posSemidef :
    ((!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ) * (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℝ).transpose).PosSemidef :=
  aggregate_posSemidef _

/-- The zero set of `z ↦ 3 z` under the change `z ↦ 2 z` of argument and value. -/
theorem test_zero_set_image :
    {z' : ℝ | (3 / 2 : ℝ) * z' = 0} = (fun z : ℝ => 2 * z) '' {z : ℝ | 3 * z = 0} :=
  zero_set_image_of_surjective (fun z : ℝ => 3 * z) (fun z' : ℝ => 3 / 2 * z') (fun z => 2 * z)
    (fun r => r) (fun z => by ring) (fun r => Iff.rfl)
    (fun y => ⟨y / 2, by ring⟩)

/-- The law `x ↦ 2 x + 1` is affine, so it commutes with every weighted mean. -/
theorem test_mean_commutes_all_families (ι : Type) (s : Finset ι) (w x : ι → ℝ) (hs : s.Nonempty)
    (hw : ∀ i ∈ s, 0 < w i) :
    (2 : ℝ) * ((∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i) + 1
      = (∑ i ∈ s, w i * (2 * x i + 1)) / ∑ i ∈ s, w i :=
  (mean_commutes_all_families_iff_affine (fun x => 2 * x + 1)).mpr (fun x => by ring) ι s w x hs hw

open AbstractPhysics.QuantumPhysics.QuantumFieldTheory in
/-- The connected value for the levels `1`, `2`, the coupling `3` and the time `5`. -/
theorem test_connected_value :
    ph (5 * (1 + 2 + 3)) - ph (5 * 1) * ph (5 * 2) = ph (5 * (1 + 2)) * (ph (3 * 5) - 1) :=
  connected_value 1 2 3 5

open AbstractPhysics.QuantumPhysics.QuantumFieldTheory in
/-- At one turn the phase is one. -/
theorem test_ph_one : ph (2 * Real.pi) = 1 :=
  (ph_eq_one_iff (2 * Real.pi)).mpr ⟨1, by simp⟩

open AbstractPhysics.AbstractStructure.Action in
/-- The first axis: the state `(1 - σ₁)/2` has the reading `-1`. -/
theorem test_direction_state_minus :
    dirMatrix ![1, 0, 0] * ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - dirMatrix ![1, 0, 0]))
      = -((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - dirMatrix ![1, 0, 0])) :=
  direction_state_minus ![1, 0, 0] (by simp [dotProduct, Fin.sum_univ_three])

/-- For three labels there is a symmetric function of two arguments that is not zero on a
repeated label. -/
theorem test_symmetric_function :
    ∃ f : (Fin 2 → Fin 3) → ℂ, (∀ (σ : Equiv.Perm (Fin 2)) (x : Fin 2 → Fin 3), f (x ∘ σ) = f x) ∧
      ∃ x : Fin 2 → Fin 3, (∀ i j, x i = x j) ∧ f x ≠ 0 :=
  symmetric_function_on_repeated 2

open Real in
/-- The phase is kept for the member with `η = 1`, `c = 2`. -/
theorem test_hyperbolic_phase (ω k dt dx : ℝ) :
    (cosh 1 * ω + 2 * sinh 1 * k) * (cosh 1 * dt + sinh 1 * dx / 2)
      - (cosh 1 * k + sinh 1 * ω / 2) * (2 * sinh 1 * dt + cosh 1 * dx) = ω * dt - k * dx :=
  hyperbolic_phase_kept 1 2 ω k dt dx (by norm_num)

open Real in
theorem test_fixed_rates :
    ((3 : ℝ) * tanh 2 + 3) / (1 + (3 * tanh 2) * 3 / 3 ^ 2) = 3 :=
  (fixed_rates_of_member 3 2 (by norm_num)).1

/-- Two weights `t` and `1 - t`: their rates add to zero. -/
theorem test_rates_sum_zero (t : ℝ) :
    ∑ i : Fin 2, (![1, -1] : Fin 2 → ℝ) i = 0 :=
  rates_sum_zero Finset.univ (fun i x => (![x, 1 - x] : Fin 2 → ℝ) i) ![1, -1] t
    (fun i _ => by
      fin_cases i
      · exact hasDerivAt_id' t
      · simpa using (hasDerivAt_id' t).const_sub 1)
    (fun x => by simp [Fin.sum_univ_two])

open AbstractPhysics.QuantumPhysics.QuantumFieldTheory in
theorem test_mixtures_difference :
    ph (1 * 5) * (ph (2 * Real.pi * 1) - 1) / 2 = 0 :=
  (mixtures_difference_zero_iff 5 (2 * Real.pi) 1).mpr ⟨1, by push_cast; ring⟩

/-- The energy `2 n + 3 m + 5 n m` from its increments. -/
theorem test_energy_formula (n m : ℕ) :
    (fun (n m : ℕ) => (2 : ℝ) * n + 3 * m + 5 * n * m) n m = 2 * n + 3 * m + 5 * n * m :=
  energy_formula (fun n m => (2 : ℝ) * n + 3 * m + 5 * n * m) 2 3 5
    (fun n m => by push_cast; ring) (fun n m => by push_cast; ring) (by simp) n m

/-- Along the first axis of the plane. -/
theorem test_norm_sq_along_unit (κ : ℝ) :
    ‖κ • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ ^ 2 = κ ^ 2 :=
  norm_sq_along_unit _ (by simp) κ

open AbstractPhysics.QuantumPhysics.QuantumFieldTheory in
theorem test_two_point_second :
    heis 1 2 3 5 lower₂ (raise₂ (basis 0 0)) 0 0 = ph (5 * 2) :=
  two_point_value₂ 1 2 3 5

open AbstractPhysics.AbstractStructure.Statistics in
/-- Two levels `0` and `1`. -/
theorem test_log_partition_second (β : ℝ) :
    HasDerivAt (deriv fun b => Real.log (levelMoment (Finset.univ : Finset (Fin 2)) ![0, 1] 0 b))
      (levelMoment (Finset.univ : Finset (Fin 2)) ![0, 1] 2 β / levelMoment Finset.univ ![0, 1] 0 β
        - (levelMoment (Finset.univ : Finset (Fin 2)) ![0, 1] 1 β
            / levelMoment Finset.univ ![0, 1] 0 β) ^ 2) β :=
  log_partition_second_derivative Finset.univ Finset.univ_nonempty ![0, 1] β

end PhaseOneTest
