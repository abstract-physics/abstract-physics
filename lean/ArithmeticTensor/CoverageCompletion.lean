import Mathlib
import ArithmeticTensor.CoverageFurther
import ArithmeticTensor.ScaleModel
import ArithmeticTensor.TurnLabels
import ArithmeticTensor.Formation
import ArithmeticTensor.Completions
import ArithmeticTensor.LightInMaterials
import PhaseOne.CoverageClassicalFurther
import ArithmeticTensor.ChargeArithmetic
import ArithmeticTensor.Transfer
import ArithmeticTensor.Chapter17Lemmas
import ArithmeticTensor.LightMaterialsProblems
import ArithmeticTensor.PrimeScaleDirections
import ArithmeticTensor.ScaleStepCascade
import ArithmeticTensor.ThreeScales
import ArithmeticTensor.ScaleKernels
import ArithmeticTensor.ChargeAcrossScales
import ArithmeticTensor.CommonLaws
import ArithmeticTensor.Cycles
import AbstractPhysics.SpacetimePhysics.MassAndInertia.MassReadout

/-!
# Further completions of statements of the topical paper on arithmetic tensor geometry

Clauses and steps of derivations of the paper that the other modules of `ArithmeticTensor` do not
contain, by statement. Where a theorem covers a special case only, its docstring says which.

* ATG.01.X02 — `diagonal_power_rank`: the terms of every degree of a diagonal tensor at two sites,
  their size and their rank; `loss_of_diag_one_two`: the loss of `diag (1, 2)`.
* ATG.01.T04, ATG.16.C01 — `regroup_keeps_coefficients`, `regroup_keeps_sizes`: the regrouping keeps
  the sizes of the coefficients; `euclidean_norm_tensor_power`, `euclidean_norm_tensor_product`: the
  Euclidean norm multiplies under tensor products.
* ATG.12.T01 — `descends_iff_between_formats`: a map between two formats;
  `invariant_under_local_maps`: faithfulness with all local maps.
* ATG.12.T02 — `exists_diagonal_form`, `rank_block_sum`, `rank_kronecker_product`: the rank on block
  sums and on products of Kronecker.
* ATG.13.X01 — `unit_distance_array_eigenvalues`: the eigenvalues and the rank.
* ATG.02.T05 — `local_loss_nonneg`: the lower bound.
* ATG.14.C02 — `expected_local_bound`, `finite_loss_bound_all_places`: expectations, and all finite
  places.
* ATG.15.T01 — `entropy_ratio_monotone`: the monotonicity up to the boundary.
* ATG.17.X02, ATG.17.X03 — `dvd_entries_of_product`, `invariant_factors_two_rows`,
  `invariant_factors_of_example`, `rotation_family_invariant_factors`, `gap_from_exponents`,
  `example_same_schmidt`: the invariant factors, the value of the gap, the coefficients of Schmidt.
* ATG.03.X02 — `periodic_level_constant_inertia`: a periodic level.
* ATG.03.C04 — `steady_circulation`: the example of a steady circulation.
* ATG.03.C05 — `exported_entropy_of_cycle`: the accounting of (1); `periodic_distribution_positive`,
  `periodic_distribution_is_equilibrium`: part (2) for weights that are not negative.
* ATG.03.C06 — `ray_least_period`: the period of the ray; `loss_of_diag_one_two`: the loss of the
  encoding.
* ATG.03.C07 — `phase_from_imbalance_and_current`: the pair of readings determines the phase.
* ATG.03.C08 — `hidden_part_planar_bound`, `two_diagonal_tensors_example`: the planar inequality and
  the example.
* ATG.04.T01 — `wave_equation_one_wave_vector`: the relation applied twice, for one wave vector.
* ATG.04.C02 — `standing_wave_energies`: the energies of the standing wave.
* ATG.04.C07 — `charge_carried_after_periods`: the charge carried after whole periods.
* ATG.04.C08 — `neutral_matter_common_unit`: neutral matter.
* ATG.06.T02 — `temperature_eq_of_levels_at_zero`: the case of equality in (3).
* ATG.06.C02 — `composite_temperature_period_form`: the form with the periods.
* ATG.06.C04 — `strong_attraction_second_bound`: the second bound, from the two bounds it uses.
* ATG.07.T01 — `piece_closes_first_at_one`, `changed_at_most_by_sign_iff`: the first closing of a
  piece, and the turns up to the sign.
* ATG.07.T02 — `composite_has_sum_of_labels`: part (5) for several turns at once.
* ATG.07.C01 — `joint_form_in_scale_coordinate`, `hasDerivAt_remaining_components`,
  `U_V_unchanged_under_place_turn`, `planes_no_common_direction`: the joint form, the remaining
  components, the coordinates `U`, `V` under `T_x`, the planes.
* ATG.08.T03 — `near_the_centre_components`: the components in (2) with their signs.
* ATG.08.C04 — `closed_scale_third_part`: part (3).
* ATG.09.C04 — `net_number_three_with_neutral`, `net_number_six_without_other_parts`: part (3).
* ATG.09.T04 — `closed_scale_laws_as_sums`, `double_length_law`, `log_ratio_of_primes_irrational`:
  the sums over the modes, the factor of the length, the steps of two primes.
* ATG.10.D01, ATG.10.C01, ATG.10.T04 — `lattice_eq_labels_unchanged_by_returns`,
  `labels_trivial_on_common_returns`, `lattice_of_operation`: a lattice is the set of the labels
  unchanged by its returns.
* ATG.10.T03 — `defect_returns`, `defect_total_labels`: the count of the returns, and part (2).
* ATG.10.C02 — `stepInteger`, `step_integer_powers`, `odd_power_mismatch`,
  `mismatch_is_label_every_step`, `closed_labels_rank`: every odd power, steps upward and downward,
  the rank.
* ATG.10.C03 — `strength_along_cascade`, `steps_within_bound`: parts (2) and (4).
* ATG.10.C04 — `silver_norm_ge_one`, `two_lines_bound`: the silver ring and the inequality.
* ATG.10.C06 — `mismatch_along_path`, `step_labels_both_signs`, `strengths_on_lattice_of_steps`:
  general paths, steps of both signs, parts (2) and (3).
* ATG.10.T06, ATG.10.T07 — `column_lattice_index`, `wholeMultiples`, `returnsOfRows`,
  `mem_returnsOfRows`, `returns_count`, `windings_count`: the returns of a lattice modulo whole turns.
* ATG.10.T07 — `networkMatrix`, `networkMatrix_rows`, `network_det_every_m`: the determinant for
  every number of lines; `stable_states_of_network`, `network_stable_states`: part (2).
-/

namespace ArithmeticTensor.CoverageCompletion

open Filter Topology Matrix
open ArithmeticTensor.Coverage ArithmeticTensor.CoverageFurther

/-! ## ATG.09.C04 (3): the net number of constituents -/

/-- ATG.09.C04 (3), first clause: with `x i` carriers and `y i` carriers of the opposite charge of the
three kinds with the charges `2/3`, `-1/3`, `-1`, and any number of neutral parts of the odd kind
(which carry no charge and do not enter the hypothesis), a total charge zero makes the net number
`a + b` of constituents divisible by three. -/
theorem net_number_three_with_neutral (x y : Fin 3 → ℕ)
    (hcharge : (2 / 3 : ℚ) * ((x 0 : ℚ) - y 0) + (-1 / 3 : ℚ) * ((x 1 : ℚ) - y 1)
      + (-1 : ℚ) * ((x 2 : ℚ) - y 2) = 0) :
    (3 : ℤ) ∣ ((x 0 : ℤ) - y 0) + ((x 1 : ℤ) - y 1) := by
  have h : (((x 0 : ℤ) - y 0) + ((x 1 : ℤ) - y 1) : ℚ)
      = ((3 * (((x 0 : ℤ) - y 0) - ((x 2 : ℤ) - y 2)) : ℤ) : ℚ) := by
    push_cast; linarith
  exact ⟨((x 0 : ℤ) - y 0) - ((x 2 : ℤ) - y 2), by exact_mod_cast h⟩

/-- ATG.09.C04 (3), second clause: if besides the constituents in thirds there are no other parts of
the odd kind (no carriers of a whole unit and no neutral parts), an even number of parts and a total
charge zero make the net number `a + b` of constituents divisible by six. -/
theorem net_number_six_without_other_parts (x y : Fin 3 → ℕ) (h2 : x 2 = 0 ∧ y 2 = 0)
    (hparts : Even (∑ i, (x i + y i)))
    (hcharge : (2 / 3 : ℚ) * ((x 0 : ℚ) - y 0) + (-1 / 3 : ℚ) * ((x 1 : ℚ) - y 1)
      + (-1 : ℚ) * ((x 2 : ℚ) - y 2) = 0) :
    (6 : ℤ) ∣ ((x 0 : ℤ) - y 0) + ((x 1 : ℤ) - y 1) := by
  have h := (conversion_of_light_counts x y 0 (by simpa using hparts) hcharge).1
  simpa [h2.1, h2.2] using h

/-! ## ATG.04.C08 (4): neutral matter -/

/-- ATG.04.C08 (4), last clause: a kind of matter with the charge zero is a whole multiple, zero, of
every unit; so kinds of matter have a common unit exactly when the kinds with a charge other than zero
have one. -/
theorem neutral_matter_common_unit {ι : Type*} (q : ι → ℝ) :
    (∀ u : ℝ, ∀ i, q i = 0 → ∃ n : ℤ, q i = n * u) ∧
    ((∃ u : ℝ, u ≠ 0 ∧ ∀ i, ∃ n : ℤ, q i = n * u) ↔
      ∃ u : ℝ, u ≠ 0 ∧ ∀ i, q i ≠ 0 → ∃ n : ℤ, q i = n * u) := by
  refine ⟨fun u i hi => ⟨0, by simp [hi]⟩, ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, fun i _ => h i⟩, ?_⟩⟩
  rintro ⟨u, hu, h⟩
  refine ⟨u, hu, fun i => ?_⟩
  by_cases hi : q i = 0
  · exact ⟨0, by simp [hi]⟩
  · exact h i hi

/-! ## ATG.08.T03 (2): the components with their signs -/

/-- ATG.08.T03 (2): `2/R` times the turn of the size `R` differs from the displacement in time by a
field whose component in time is `(t² + r²)/R²` and whose component along a place coordinate `x` is
`2 t x / R²`, with these signs. -/
theorem near_the_centre_components {R : ℝ} (hR : R ≠ 0) (t r2 x : ℝ) :
    2 / R * LightLabels.Ht R t r2 - 1 = (t ^ 2 + r2) / R ^ 2 ∧
      2 / R * LightLabels.Hx R t x = 2 * t * x / R ^ 2 := by
  unfold LightLabels.Ht LightLabels.Hx
  constructor
  · field_simp; ring
  · field_simp

/-! ## ATG.06.T02 (3): the case of equality -/

/-- ATG.06.T02 (3), the case of equality: when all levels lie at zero the response is
`(β/4) ∑ c_k`, so that the temperature with `V χ = 1` is exactly `(V/4) ∑ c_k`. -/
theorem temperature_eq_of_levels_at_zero {K : Type*} (s : Finset K) (c ξ : K → ℝ) {V β : ℝ}
    (hβ : 0 < β) (hξ : ∀ k ∈ s, ξ k = 0) :
    Formation.response s c ξ β = β / 4 * ∑ k ∈ s, c k ∧
      (V * Formation.response s c ξ β = 1 ↔ 1 / β = V * (∑ k ∈ s, c k) / 4) := by
  have h : Formation.response s c ξ β = β / 4 * ∑ k ∈ s, c k := by
    unfold Formation.response
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hξ k hk]; simp [Formation.ratio]; ring
  refine ⟨h, ?_⟩
  rw [h]
  constructor
  · intro e; field_simp; linarith
  · intro e; field_simp at e; linarith

/-! ## ATG.06.C02: the form with the periods -/

/-- ATG.06.C02, the form with the flux periods: with `T_g = T₁ g^{-(1 + 2/d)}` and the periods in the
ratio `P_g / P₁ = 1 / g`, the temperatures are in the ratio `(P_g / P₁)^{1 + 2/d}`. -/
theorem composite_temperature_period_form {T1 Tg P1 Pg d : ℝ} {g : ℕ} (hg : 0 < g) (hT1 : T1 ≠ 0)
    (h : Tg = T1 * (g : ℝ) ^ (-(1 + 2 / d))) (hP : Pg / P1 = 1 / g) :
    Tg / T1 = (Pg / P1) ^ (1 + 2 / d) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  rw [h, hP, one_div, Real.inv_rpow hg'.le, ← Real.rpow_neg hg'.le]
  field_simp

/-! ## ATG.03.C07 (1): the pair of readings determines the phase -/

/-- ATG.03.C07 (1): the readings `z = cos φ` and `j = sin φ` together determine `φ` modulo a full
circle, while `z` alone leaves the two passages `φ` and `-φ`. -/
theorem phase_from_imbalance_and_current (φ ψ : ℝ) :
    (Real.cos φ = Real.cos ψ ∧ Real.sin φ = Real.sin ψ ↔ ∃ n : ℤ, φ = ψ + n * (2 * Real.pi)) ∧
    (Real.cos φ = Real.cos ψ ↔
      ∃ n : ℤ, φ = ψ + n * (2 * Real.pi) ∨ φ = -ψ + n * (2 * Real.pi)) := by
  constructor
  · constructor
    · rintro ⟨hc, hs⟩
      have h : Complex.exp (φ * Complex.I) = Complex.exp (ψ * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs]
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
      refine ⟨n, ?_⟩
      have h2 : (φ : ℂ) * Complex.I = ((ψ + n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        rw [hn]; push_cast; ring
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h2
    · rintro ⟨n, rfl⟩
      exact ⟨Real.cos_add_int_mul_two_pi ψ n, Real.sin_add_int_mul_two_pi ψ n⟩
  · rw [Real.cos_eq_cos_iff]
    constructor
    · rintro ⟨k, h | h⟩
      · exact ⟨-k, Or.inl (by push_cast; linarith)⟩
      · exact ⟨k, Or.inr (by linarith)⟩
    · rintro ⟨n, h | h⟩
      · exact ⟨-n, Or.inl (by push_cast; linarith)⟩
      · exact ⟨n, Or.inr (by linarith)⟩

/-! ## ATG.07.T01: the first closing of a piece, and the turns up to the sign -/

/-- ATG.07.T01 (3): along the direction `(q', -p')`, with `p'` and `q'` without common divisor, the
curve of a piece closes for the first time at the parameter one: for no parameter `s` strictly between
zero and one have both turns advanced by whole circles (at `s = 1` they have, by `piece_closes`). -/
theorem piece_closes_first_at_one {p' q' : ℤ} (h : IsCoprime p' q') {s : ℝ} (h0 : 0 < s)
    (h1 : s < 1) : ¬ ((∃ a : ℤ, s * q' = a) ∧ ∃ b : ℤ, s * (-p' : ℝ) = b) := by
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  obtain ⟨u, v, huv⟩ := h
  have hs : s = ((v * a - u * b : ℤ) : ℝ) := by
    have e : ((u * p' + v * q' : ℤ) : ℝ) = 1 := by exact_mod_cast huv
    push_cast at e ⊢
    calc s = s * (u * p' + v * q') := by rw [e, mul_one]
      _ = v * (s * q') - u * (s * (-p' : ℝ)) := by ring
      _ = v * a - u * b := by rw [ha, hb]
  rw [hs] at h0 h1
  have h0' : (0 : ℤ) < v * a - u * b := by exact_mod_cast h0
  have h1' : v * a - u * b < (1 : ℤ) := by exact_mod_cast h1
  omega

/-- ATG.07.T01 (5): a part with the labels `n` is changed at most by its sign, that is, its factor
under the turn `θ` is one or minus one, exactly when twice `⟨n,θ⟩` is an integer; for two turns, when
`2 (p θ₁ + q θ₂)` is an integer. -/
theorem changed_at_most_by_sign_iff {ι : Type*} [Fintype ι] (n : ι → ℤ) (θ : ι → ℝ) :
    (turnFactor n θ = 1 ∨ turnFactor n θ = -1) ↔ ∃ m : ℤ, 2 * ∑ i, (n i : ℝ) * θ i = m := by
  have key : turnFactor n θ ^ 2 = turnFactor (2 • n) θ := by
    unfold turnFactor
    rw [← Complex.exp_natCast_mul]
    congr 1
    simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h2 : (turnFactor n θ = 1 ∨ turnFactor n θ = -1) ↔ turnFactor n θ ^ 2 = 1 := by
    rw [sq, mul_self_eq_one_iff]
  rw [h2, key, turnFactor_eq_one_iff]
  unfold ManyLabels.Fixes
  refine exists_congr fun m => ?_
  rw [Finset.mul_sum]
  refine Eq.congr (Finset.sum_congr rfl fun i _ => ?_) rfl
  simp only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  push_cast; ring

/-! ## ATG.07.C01: the joint form, the remaining components, the planes -/

/-- ATG.07.C01, the joint form in the coordinate `z = e^{-as}`: for a displacement with the components
`dt`, `dx`, `dy`, `dw` of time and place and `ds` of the scale, the form
`-e^{2as} dt² + e^{2as} dx² + ds²` of premise SC is, with `dz = -a z ds` and the units of time and
place changed by the one factor `a`, the form `(-dt² + dx² + dz²)/z²` up to the constant factor
`1/a²`. -/
theorem joint_form_in_scale_coordinate {a : ℝ} (ha : a ≠ 0) (s dt dx dy dw ds : ℝ) :
    -Real.exp (2 * a * s) * dt ^ 2 + Real.exp (2 * a * s) * (dx ^ 2 + dy ^ 2 + dw ^ 2) + ds ^ 2
      = 1 / a ^ 2 * ((-(a * dt) ^ 2 + (a * dx) ^ 2 + (a * dy) ^ 2 + (a * dw) ^ 2
          + (-a * Real.exp (-a * s) * ds) ^ 2) / Real.exp (-a * s) ^ 2) := by
  have hz : Real.exp (-a * s) ≠ 0 := (Real.exp_pos _).ne'
  have e : Real.exp (2 * a * s) * Real.exp (-a * s) ^ 2 = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  have e' : Real.exp (2 * a * s) = 1 / Real.exp (-a * s) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hz)]; exact e
  rw [e']
  field_simp
  ring

/-- ATG.07.C01 (1), the remaining components: the components along the second and third place
coordinate of the fields `T_ts` and `T_xs`, and all components of `T_x`, have along any displacement
the rates of change given by `dH`, `dK` and `dJ`. -/
theorem hasDerivAt_remaining_components (p v : ScaleModel.P) :
    (HasDerivAt (fun ε => (ScaleModel.H (ScaleModel.mv p v ε)).y) (ScaleModel.dH p v).y 0 ∧
      HasDerivAt (fun ε => (ScaleModel.H (ScaleModel.mv p v ε)).w) (ScaleModel.dH p v).w 0) ∧
    (HasDerivAt (fun ε => (ScaleModel.K (ScaleModel.mv p v ε)).y) (ScaleModel.dK p v).y 0 ∧
      HasDerivAt (fun ε => (ScaleModel.K (ScaleModel.mv p v ε)).w) (ScaleModel.dK p v).w 0) ∧
    (HasDerivAt (fun ε => (ScaleModel.J (ScaleModel.mv p v ε)).t) (ScaleModel.dJ p v).t 0 ∧
      HasDerivAt (fun ε => (ScaleModel.J (ScaleModel.mv p v ε)).x) (ScaleModel.dJ p v).x 0 ∧
      HasDerivAt (fun ε => (ScaleModel.J (ScaleModel.mv p v ε)).y) (ScaleModel.dJ p v).y 0 ∧
      HasDerivAt (fun ε => (ScaleModel.J (ScaleModel.mv p v ε)).w) (ScaleModel.dJ p v).w 0 ∧
      HasDerivAt (fun ε => (ScaleModel.J (ScaleModel.mv p v ε)).z) (ScaleModel.dJ p v).z 0) := by
  have aux := ScaleModel.hasDerivAt_aux
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · refine (aux (ScaleModel.H p).y (ScaleModel.dH p v).y (v.t * v.y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => ?_)
    simp only [ScaleModel.H, ScaleModel.dH, ScaleModel.mv]; ring
  · refine (aux (ScaleModel.H p).w (ScaleModel.dH p v).w (v.t * v.w)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => ?_)
    simp only [ScaleModel.H, ScaleModel.dH, ScaleModel.mv]; ring
  · refine (aux (ScaleModel.K p).y (ScaleModel.dK p v).y (v.x * v.y)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => ?_)
    simp only [ScaleModel.K, ScaleModel.dK, ScaleModel.mv]; ring
  · refine (aux (ScaleModel.K p).w (ScaleModel.dK p v).w (v.x * v.w)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => ?_)
    simp only [ScaleModel.K, ScaleModel.dK, ScaleModel.mv]; ring
  · simpa [ScaleModel.J, ScaleModel.dJ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · simpa [ScaleModel.J, ScaleModel.dJ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · refine (aux (ScaleModel.J p).y (ScaleModel.dJ p v).y 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => ?_)
    simp only [ScaleModel.J, ScaleModel.dJ, ScaleModel.mv]; ring
  · refine (aux (ScaleModel.J p).w (ScaleModel.dJ p v).w 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε => ?_)
    simp only [ScaleModel.J, ScaleModel.dJ, ScaleModel.mv]; ring
  · simpa [ScaleModel.J, ScaleModel.dJ] using hasDerivAt_const (0 : ℝ) (0 : ℝ)

/-- ATG.07.C01 (2): the coordinates `U` and `V` do not change under `T_x`. -/
theorem U_V_unchanged_under_place_turn (p : ScaleModel.P) :
    ScaleModel.rate (ScaleModel.uz p) (ScaleModel.duz p (ScaleModel.J p)) p.z (ScaleModel.J p).z = 0 ∧
    ScaleModel.rate (ScaleModel.vz p) (ScaleModel.dvz p (ScaleModel.J p)) p.z (ScaleModel.J p).z = 0 := by
  constructor <;> simp [ScaleModel.rate, ScaleModel.duz, ScaleModel.dvz, ScaleModel.J] <;> ring_nf <;>
    simp

/-- ATG.07.C01 (2): the three planes `(U,T)`, `(X₁,V)` and `(X₂,X₃)` of the six coordinates
`U, T, X₁, X₂, X₃, V` (numbered `0` to `5`) have no common direction: a vector that lies in the sum of
two of them and in the third is zero, and the three together are the whole space. -/
theorem planes_no_common_direction (a b c : Fin 6 → ℝ)
    (ha : ∀ i, i ≠ 0 → i ≠ 1 → a i = 0) (hb : ∀ i, i ≠ 2 → i ≠ 5 → b i = 0)
    (hc : ∀ i, i ≠ 3 → i ≠ 4 → c i = 0) (h : a + b + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h' : ∀ i, a i + b i + c i = 0 := fun i => by simpa using congrFun h i
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · change a i = 0
    by_cases hi : i = 0 ∨ i = 1
    · have h1 := h' i
      have h2 := hb i (by rcases hi with rfl | rfl <;> decide) (by rcases hi with rfl | rfl <;> decide)
      have h3 := hc i (by rcases hi with rfl | rfl <;> decide) (by rcases hi with rfl | rfl <;> decide)
      linarith
    · exact ha i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))
  · change b i = 0
    by_cases hi : i = 2 ∨ i = 5
    · have h1 := h' i
      have h2 := ha i (by rcases hi with rfl | rfl <;> decide) (by rcases hi with rfl | rfl <;> decide)
      have h3 := hc i (by rcases hi with rfl | rfl <;> decide) (by rcases hi with rfl | rfl <;> decide)
      linarith
    · exact hb i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))
  · change c i = 0
    by_cases hi : i = 3 ∨ i = 4
    · have h1 := h' i
      have h2 := ha i (by rcases hi with rfl | rfl <;> decide) (by rcases hi with rfl | rfl <;> decide)
      have h3 := hb i (by rcases hi with rfl | rfl <;> decide) (by rcases hi with rfl | rfl <;> decide)
      linarith
    · exact hc i (fun h => hi (Or.inl h)) (fun h => hi (Or.inr h))

/-! ## ATG.10.T07 (1): the determinant of the network for every number of lines -/

/-- ATG.10.T07: the matrix `C` of the conversions of a network of `m + 1` lines: the row `i < m` is the
conversion of the lines `1` and `i + 1` into the line `i + 2`, the last row the conversion of the pump
into the line `1` and twice the last line (lines counted from one, columns from zero). -/
def networkMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Fin.lastCases (Pi.single 0 1 + 2 • Pi.single (Fin.last m) 1)
    (fun i : Fin m => -Pi.single 0 1 - Pi.single i.castSucc 1 + Pi.single i.succ 1)

/-- ATG.10.T07: the rows of `networkMatrix` are the rows `networkRows` of the network. -/
theorem networkMatrix_rows (m : ℕ) : Set.range (networkMatrix m) = networkRows m := by
  ext r
  simp only [networkRows, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.lastCases with
    | last => right; simp [networkMatrix]
    | cast i => left; exact ⟨i, by simp [networkMatrix]⟩
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨i.castSucc, by simp [networkMatrix]⟩
    · exact ⟨Fin.last m, by simp [networkMatrix]⟩

/-- ATG.10.T07 (1): for every number `m + 1 ≥ 1` of lines the determinant of the matrix of the
conversions is `(-1)^m (2 (m + 1) + 1)`; its absolute value is the order `2 (m + 1) + 1` of the group
of the classes. -/
theorem network_det_every_m (m : ℕ) :
    (networkMatrix m).det = (-1) ^ m * (2 * m + 3) ∧ (networkMatrix m).det.natAbs = 2 * m + 3 := by
  have hdet : (networkMatrix m).det = (-1) ^ m * (2 * m + 3) := by
    -- the matrix `U`: the identity with the first column replaced by `(1, 2, …, m + 1)`
    obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ,
        ∀ i j, U i j = if j = 0 then ((i : ℕ) : ℤ) + 1 else if i = j then 1 else 0 :=
      ⟨fun i j => if j = 0 then ((i : ℕ) : ℤ) + 1 else if i = j then 1 else 0, fun _ _ => rfl⟩
    have hUdet : U.det = 1 := by
      have htri : U.IsLowerTriangular := by
        intro i j hij
        have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
        have hj : j ≠ 0 := fun h => by subst h; exact absurd hij' (Fin.not_lt_zero i)
        simp [hU, hj, hij'.ne]
      rw [Matrix.det_of_isLowerTriangular _ htri]
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : i = 0
      · subst hi; simp [hU]
      · simp [hU, hi]
    have hψs : ∀ j : Fin (m + 1),
        ∑ k : Fin (m + 1), (Pi.single j (1 : ℤ) : Fin (m + 1) → ℤ) k * (((k : ℕ) : ℤ) + 1)
          = ((j : ℕ) : ℤ) + 1 := fun j => by
      simp [Pi.single_apply]
    have hmul0 : ∀ i, (networkMatrix m * U) i 0
        = ∑ k, networkMatrix m i k * (((k : ℕ) : ℤ) + 1) := fun i => by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [hU]; simp
    have hmulS : ∀ i (j : Fin m), (networkMatrix m * U) i j.succ = networkMatrix m i j.succ :=
      fun i j => by
        rw [Matrix.mul_apply, Finset.sum_eq_single j.succ]
        · rw [hU]; simp [Fin.succ_ne_zero]
        · intro k _ hk; rw [hU]; simp [Fin.succ_ne_zero, hk]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hcol0 : ∀ i, (networkMatrix m * U) i 0
        = if i = Fin.last m then (2 * m + 3 : ℤ) else 0 := by
      intro i
      rw [hmul0]
      induction i using Fin.lastCases with
      | last =>
        simp only [networkMatrix, Fin.lastCases_last, Pi.add_apply, Pi.smul_apply, add_mul,
          smul_mul_assoc, Finset.sum_add_distrib, ← Finset.smul_sum, hψs]
        simp
        ring
      | cast i =>
        have hne : i.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last i).ne
        simp only [networkMatrix, Fin.lastCases_castSucc, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
          add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib, hψs]
        simp [hne]
        ring
    have hent : ∀ i j : Fin m, (networkMatrix m * U) i.castSucc j.succ
        = (if i.succ = j.succ then 1 else 0) - if i.castSucc = j.succ then 1 else 0 := by
      intro i j
      rw [hmulS]
      simp only [networkMatrix, Fin.lastCases_castSucc, Pi.add_apply, Pi.sub_apply, Pi.neg_apply,
        Pi.single_apply, eq_comm (a := j.succ)]
      have h0 : ¬ (0 : Fin (m + 1)) = j.succ := fun h => Fin.succ_ne_zero j h.symm
      simp [h0]
      ring
    have hminor : ((networkMatrix m * U).submatrix (Fin.last m).succAbove Fin.succ).det = 1 := by
      have htri : ((networkMatrix m * U).submatrix (Fin.last m).succAbove Fin.succ).IsLowerTriangular := by
        intro i j hij
        have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
        simp only [Matrix.submatrix_apply, Fin.succAbove_last, hent]
        have h1 : i.succ ≠ j.succ := fun h => hij'.ne (Fin.succ_injective _ h)
        have h2 : i.castSucc ≠ j.succ := fun h => by
          have := congrArg Fin.val h
          simp only [Fin.val_castSucc, Fin.val_succ] at this
          have := Fin.lt_def.mp hij'
          omega
        simp [h1, h2]
      rw [Matrix.det_of_isLowerTriangular _ htri]
      refine Finset.prod_eq_one fun i _ => ?_
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, hent]
      have h2 : i.castSucc ≠ i.succ := fun h => by
        have := congrArg Fin.val h
        simp at this
      simp [h2]
    have h1 : (networkMatrix m * U).det = (-1) ^ m * (2 * m + 3) := by
      rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last m)]
      · rw [hcol0, hminor]; simp
      · intro i _ hi; rw [hcol0]; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [Matrix.det_mul, hUdet, mul_one] at h1
    exact h1
  refine ⟨hdet, ?_⟩
  rw [hdet, Int.natAbs_mul, Int.natAbs_pow]
  simp
  omega

/-! ## ATG.12.T02: the rank on block sums and on products of Kronecker -/

section RankLaws

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- ATG.12.T02, a step of the proof: a square matrix over a field is brought by invertible matrices
on the two sides to a diagonal matrix, and its rank is the number of the non-zero diagonal entries. -/
theorem exists_diagonal_form [DecidableEq K] (M : Matrix m m K) :
    ∃ (V U : Matrix m m K) (w : m → K), IsUnit V.det ∧ IsUnit U.det ∧
      V * M * U = Matrix.diagonal w ∧ M.rank = Fintype.card {i // w i ≠ 0} := by
  obtain ⟨V, U, e, hV, hU, h⟩ := Matrix.exists_rank_normal_form M
  have hV' : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hU' : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hd : (Matrix.fromBlocks (1 : Matrix (Fin M.rank) (Fin M.rank) K) 0 0
      (0 : Matrix (Fin (Fintype.card m - M.rank)) (Fin (Fintype.card m - M.rank)) K)).submatrix e e
        = Matrix.diagonal ((Sum.elim (fun _ => (1 : K)) fun _ => (0 : K)) ∘ e) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal,
      Matrix.submatrix_diagonal_equiv]
  refine ⟨V, U, _, hV', hU', h.trans hd, ?_⟩
  have hr : (V * M * U).rank = M.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det U _ hU', Matrix.rank_mul_eq_right_of_isUnit_det V _ hV']
  refine hr.symm.trans ?_
  rw [h.trans hd, Matrix.rank_diagonal]

/-- ATG.12.T02: the rank adds on block sums, for square matrices over a field. -/
theorem rank_block_sum (A : Matrix m m K) (B : Matrix n n K) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  obtain ⟨V₁, U₁, w₁, hV₁, hU₁, h₁, r₁⟩ := exists_diagonal_form A
  obtain ⟨V₂, U₂, w₂, hV₂, hU₂, h₂, r₂⟩ := exists_diagonal_form B
  have hV : IsUnit (Matrix.fromBlocks V₁ 0 0 V₂).det := by
    rw [Matrix.det_fromBlocks_zero₁₂]; exact hV₁.mul hV₂
  have hU : IsUnit (Matrix.fromBlocks U₁ 0 0 U₂).det := by
    rw [Matrix.det_fromBlocks_zero₁₂]; exact hU₁.mul hU₂
  have hmul : Matrix.fromBlocks V₁ 0 0 V₂ * Matrix.fromBlocks A 0 0 B * Matrix.fromBlocks U₁ 0 0 U₂
      = Matrix.diagonal (Sum.elim w₁ w₂) := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_diagonal,
      ← h₁, ← h₂]
    simp
  have hr : (Matrix.fromBlocks A 0 0 B).rank = (Matrix.diagonal (Sum.elim w₁ w₂)).rank := by
    rw [← hmul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hU,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hV]
  rw [hr, Matrix.rank_diagonal, r₁, r₂, ← Fintype.card_sum]
  exact Fintype.card_congr (Equiv.subtypeSum (p := fun s => Sum.elim w₁ w₂ s ≠ 0))

/-- ATG.12.T02: the rank multiplies under the product of Kronecker, for square matrices over a
field. -/
theorem rank_kronecker_product (A : Matrix m m K) (B : Matrix n n K) :
    (Matrix.kroneckerMap (· * ·) A B).rank = A.rank * B.rank := by
  classical
  obtain ⟨V₁, U₁, w₁, hV₁, hU₁, h₁, r₁⟩ := exists_diagonal_form A
  obtain ⟨V₂, U₂, w₂, hV₂, hU₂, h₂, r₂⟩ := exists_diagonal_form B
  have hV : IsUnit (Matrix.kroneckerMap (· * ·) V₁ V₂).det := by
    rw [Matrix.det_kronecker]; exact (hV₁.pow _).mul (hV₂.pow _)
  have hU : IsUnit (Matrix.kroneckerMap (· * ·) U₁ U₂).det := by
    rw [Matrix.det_kronecker]; exact (hU₁.pow _).mul (hU₂.pow _)
  have hmul : Matrix.kroneckerMap (· * ·) V₁ V₂ * Matrix.kroneckerMap (· * ·) A B
      * Matrix.kroneckerMap (· * ·) U₁ U₂
        = Matrix.diagonal fun p : m × n => w₁ p.1 * w₂ p.2 := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, h₁, h₂,
      Matrix.diagonal_kronecker_diagonal]
  have hr : (Matrix.kroneckerMap (· * ·) A B).rank
      = (Matrix.diagonal fun p : m × n => w₁ p.1 * w₂ p.2).rank := by
    rw [← hmul, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hU,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hV]
  rw [hr, Matrix.rank_diagonal, r₁, r₂, ← Fintype.card_prod]
  refine Fintype.card_congr ((Equiv.subtypeEquivRight fun p => ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun i => w₁ i ≠ 0) (q := fun j => w₂ j ≠ 0)))
  exact mul_ne_zero_iff

end RankLaws

/-! ## ATG.16.C01, ATG.01.T04: the regrouping and the sizes of the coefficients -/

section RegroupingSizes

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : σ → Type*} [∀ x, Fintype (ι x)]

/-- ATG.16.C01 (1), ATG.01.T04: the regrouping permutes the coefficients of a power. So every property
of all coefficients holds for the regrouped power exactly when it holds for the power (divisibility by
a given scalar, a bound for the absolute values), and every sum of a function of the coefficients is
unchanged (the Euclidean norm). -/
theorem regroup_keeps_coefficients {k : Type*} [CommSemiring k] (T : (∀ x, ι x) → k) (n : ℕ) :
    (∀ P : k → Prop, (∀ w : ∀ x, Fin n → ι x, P (tensorPow T n ((regroup n).symm w))) ↔
      ∀ j : Fin n → ∀ x, ι x, P (tensorPow T n j)) ∧
    ∀ φ : k → ℝ, ∑ w : ∀ x, Fin n → ι x, φ (tensorPow T n ((regroup n).symm w))
      = ∑ j : Fin n → ∀ x, ι x, φ (tensorPow T n j) := by
  refine ⟨fun P => ⟨fun h j => ?_, fun h w => h _⟩, fun φ => ?_⟩
  · simpa using h (regroup n j)
  · exact Equiv.sum_comp (regroup n).symm fun j => φ (tensorPow T n j)

/-- ATG.16.C01 (1): in particular the regrouping keeps divisibility of the coefficients by an integer,
the largest absolute value of a coefficient and the sum of the squares of the absolute values. -/
theorem regroup_keeps_sizes (T : (∀ x, ι x) → ℤ) (n : ℕ) :
    (∀ d : ℤ, (∀ w : ∀ x, Fin n → ι x, d ∣ tensorPow T n ((regroup n).symm w)) ↔
      ∀ j : Fin n → ∀ x, ι x, d ∣ tensorPow T n j) ∧
    (∀ B : ℤ, (∀ w : ∀ x, Fin n → ι x, |tensorPow T n ((regroup n).symm w)| ≤ B) ↔
      ∀ j : Fin n → ∀ x, ι x, |tensorPow T n j| ≤ B) ∧
    ∑ w : ∀ x, Fin n → ι x, ((tensorPow T n ((regroup n).symm w) : ℤ) : ℝ) ^ 2
      = ∑ j : Fin n → ∀ x, ι x, ((tensorPow T n j : ℤ) : ℝ) ^ 2 :=
  ⟨fun d => (regroup_keeps_coefficients T n).1 fun c => d ∣ c,
    fun B => (regroup_keeps_coefficients T n).1 fun c => |c| ≤ B,
    (regroup_keeps_coefficients T n).2 fun c => (c : ℝ) ^ 2⟩

/-- ATG.16.C01 (3): the Euclidean norm multiplies under tensor powers, at each embedding: for
coefficients in a field with a multiplicative norm (the complex numbers, into which an embedding
carries the coefficients), the sum of the squared norms of the coefficients of the `n`-th power is the
`n`-th power of that of the tensor. -/
theorem euclidean_norm_tensor_power {k : Type*} [NormedField k] (T : (∀ x, ι x) → k) (n : ℕ) :
    ∑ j : Fin n → ∀ x, ι x, ‖tensorPow T n j‖ ^ 2 = (∑ i : ∀ x, ι x, ‖T i‖ ^ 2) ^ n := by
  rw [Fintype.sum_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tensorPow, norm_prod, Finset.prod_pow]

/-- ATG.16.C01 (3): the Euclidean norm multiplies under the tensor product of two tensors, at each
embedding: the coefficients of the product are the products of the coefficients. -/
theorem euclidean_norm_tensor_product {k : Type*} [NormedField k] {I J : Type*} [Fintype I]
    [Fintype J] (S : I → k) (T : J → k) :
    ∑ p : I × J, ‖S p.1 * T p.2‖ ^ 2 = (∑ i, ‖S i‖ ^ 2) * ∑ j, ‖T j‖ ^ 2 := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_mul, mul_pow]

end RegroupingSizes

/-! ## ATG.01.X02: equal ranks in every degree -/

/-- ATG.01.X02: at two sites with `V_x = ℚ²`, the term of degree `n` of a diagonal tensor
`diag (w 0, w 1)`, regrouped by site, is as a matrix on the words of length `n` the diagonal matrix of
the products of the entries; it has `2^n` rows and columns, and if no entry is zero its rank is `2^n`.
So the identity and `diag (1, 2)` have the same rank in every degree. -/
theorem diagonal_power_rank (w : Fin 2 → ℚ) (n : ℕ) :
    (Matrix.of fun a b : Fin n → Fin 2 =>
        tensorPow (ι := fun _ : Fin 2 => Fin 2)
          (fun i => Matrix.diagonal w (i 0) (i 1)) n
          ((regroup (ι := fun _ : Fin 2 => Fin 2) n).symm fun x => if x = 0 then a else b))
      = Matrix.diagonal (fun a : Fin n → Fin 2 => ∏ c, w (a c)) ∧
    Fintype.card (Fin n → Fin 2) = 2 ^ n ∧
    ((∀ i, w i ≠ 0) →
      (Matrix.of fun a b : Fin n → Fin 2 =>
        tensorPow (ι := fun _ : Fin 2 => Fin 2)
          (fun i => Matrix.diagonal w (i 0) (i 1)) n
          ((regroup (ι := fun _ : Fin 2 => Fin 2) n).symm fun x => if x = 0 then a else b)).rank
        = 2 ^ n) := by
  have hM : (Matrix.of fun a b : Fin n → Fin 2 =>
        tensorPow (ι := fun _ : Fin 2 => Fin 2)
          (fun i => Matrix.diagonal w (i 0) (i 1)) n
          ((regroup (ι := fun _ : Fin 2 => Fin 2) n).symm fun x => if x = 0 then a else b))
      = Matrix.diagonal (fun a : Fin n → Fin 2 => ∏ c, w (a c)) := by
    ext a b
    rw [Matrix.of_apply, regroup_power]
    by_cases hab : a = b
    · subst hab
      simp
    · rw [Matrix.diagonal_apply_ne _ hab]
      obtain ⟨c, hc⟩ : ∃ c, a c ≠ b c := by
        by_contra h
        exact hab (funext fun c => not_not.mp fun hne => h ⟨c, hne⟩)
      refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
      simp [hc]
  have hcard : Fintype.card (Fin n → Fin 2) = 2 ^ n := by simp
  refine ⟨hM, hcard, fun hw => ?_⟩
  rw [hM, Matrix.rank_diagonal, ← hcard]
  refine Fintype.card_congr (Equiv.subtypeUnivEquiv fun a => ?_)
  exact Finset.prod_ne_zero_iff.mpr fun c _ => hw (a c)

/-! ## ATG.13.X01: the eigenvalues of the array of sites at mutual distance one -/

/-- ATG.13.X01: for `m + 1` sites at mutual distance one the array `B` has the diagonal `1` and the
other entries `1/2`. Its eigenvalues are `(m + 1)/2`, on the vector of equal entries, and `1/2`, on
every vector whose entries add to zero; these vectors together span, so that there are no others; and
the rank is `m`. For three sites the eigenvalues are `3/2`, `1/2`; for four sites `2`, `1/2`, `1/2`
and the rank is three. -/
theorem unit_distance_array_eigenvalues (m : ℕ) :
    (Matrix.of fun i j : Fin m => if i = j then (1 : ℝ) else 1 / 2) *ᵥ (fun _ => 1)
        = ((m + 1 : ℝ) / 2) • (fun _ => (1 : ℝ)) ∧
    (∀ v : Fin m → ℝ, ∑ i, v i = 0 →
      (Matrix.of fun i j : Fin m => if i = j then (1 : ℝ) else 1 / 2) *ᵥ v = (1 / 2 : ℝ) • v) ∧
    (m ≠ 0 → ∀ v : Fin m → ℝ, ∃ (c : ℝ) (u : Fin m → ℝ), ∑ i, u i = 0 ∧ v = c • (fun _ => 1) + u) ∧
    (Matrix.of fun i j : Fin m => if i = j then (1 : ℝ) else 1 / 2).rank = m := by
  have hB : ∀ v : Fin m → ℝ, (Matrix.of fun i j : Fin m => if i = j then (1 : ℝ) else 1 / 2) *ᵥ v
      = fun i => (1 / 2 : ℝ) * v i + 1 / 2 * ∑ j, v j := by
    intro v
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    have e : ∀ j, (if i = j then (1 : ℝ) else 1 / 2) * v j
        = 1 / 2 * v j + if i = j then 1 / 2 * v j else 0 := fun j => by
      split_ifs <;> ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring
  refine ⟨?_, fun v hv => ?_, fun hm v => ?_, ?_⟩
  · rw [hB]; funext i; simp; ring
  · rw [hB, hv]; funext i; simp
  · have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    refine ⟨(∑ i, v i) / m, fun i => v i - (∑ i, v i) / m, ?_, ?_⟩
    · simp [Finset.sum_sub_distrib]; field_simp; simp
    · funext i; simp
  · have hinj : Function.Injective
        (Matrix.of fun i j : Fin m => if i = j then (1 : ℝ) else 1 / 2).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      rw [Matrix.mulVecLin_apply, hB] at hv
      have hi : ∀ i, v i + ∑ j, v j = 0 := fun i => by
        have := congrFun hv i; simp only [Pi.zero_apply] at this; linarith
      have hs : (∑ j, v j) * (1 + m) = 0 := by
        have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hi i
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at this
        linarith
      have hs0 : ∑ j, v j = 0 := by
        rcases mul_eq_zero.mp hs with h | h
        · exact h
        · exact absurd h (by positivity)
      funext i
      have := hi i
      simp only [Pi.zero_apply]; linarith
    rw [Matrix.coe_mulVecLin] at hinj
    rw [Matrix.rank_of_isUnit _ (Matrix.mulVec_injective_iff_isUnit.mp hinj)]
    simp

/-! ## ATG.17.X02, ATG.17.X03: the invariant factors of a matrix of two rows, and the gap -/

/-- A step for ATG.17.X02 and ATG.17.X03: a common divisor of the entries of an integer matrix divides
the entries of its products with integer matrices on the two sides. -/
theorem dvd_entries_of_product {n : Type*} [Fintype n] (d : ℤ) (P M Q : Matrix n n ℤ)
    (h : ∀ i j, d ∣ M i j) (i j : n) : d ∣ (P * M * Q) i j := by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun k _ => Dvd.dvd.mul_right ?_ _
  rw [Matrix.mul_apply]
  exact Finset.dvd_sum fun l _ => Dvd.dvd.mul_left (h l k) _

/-- ATG.17.X02, ATG.17.X03: the two invariant factors of an integer matrix of two rows and columns.
If invertible integer matrices on the two sides bring `A` to the diagonal form with the entries `d₁`,
`d₂`, `d₁` dividing `d₂` (the normal form of Smith), then `d₁` is, up to its sign, the greatest common
divisor of the entries of `A`, and `d₁ d₂` is, up to its sign, the determinant of `A`. -/
theorem invariant_factors_two_rows (A U V : Matrix (Fin 2) (Fin 2) ℤ) (hU : IsUnit U.det)
    (hV : IsUnit V.det) (d₁ d₂ : ℤ) (h : U * A * V = Matrix.diagonal ![d₁, d₂]) (hd : d₁ ∣ d₂) :
    d₁.natAbs = Nat.gcd (Int.gcd (A 0 0) (A 0 1)) (Int.gcd (A 1 0) (A 1 1)) ∧
      (d₁ * d₂).natAbs = A.det.natAbs := by
  set g : ℕ := Nat.gcd (Int.gcd (A 0 0) (A 0 1)) (Int.gcd (A 1 0) (A 1 1)) with hg
  have hgA : ∀ i j, (g : ℤ) ∣ A i j := by
    have h00 : (g : ℤ) ∣ A 0 0 :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans (Int.gcd_dvd_left _ _)
    have h01 : (g : ℤ) ∣ A 0 1 :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)).trans (Int.gcd_dvd_right _ _)
    have h10 : (g : ℤ) ∣ A 1 0 :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans (Int.gcd_dvd_left _ _)
    have h11 : (g : ℤ) ∣ A 1 1 :=
      (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)).trans (Int.gcd_dvd_right _ _)
    intro i j
    fin_cases i <;> fin_cases j <;> assumption
  have h1 : (g : ℤ) ∣ d₁ := by
    have := dvd_entries_of_product (g : ℤ) U A V hgA 0 0
    rw [h] at this
    simpa using this
  have hA : A = U⁻¹ * Matrix.diagonal ![d₁, d₂] * V⁻¹ := by
    rw [← h]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv V hV, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul U hU, Matrix.one_mul]
  have hD : ∀ i j, d₁ ∣ (Matrix.diagonal ![d₁, d₂] : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hd]
  have h2 : ∀ i j, d₁ ∣ A i j := fun i j => by
    rw [hA]; exact dvd_entries_of_product d₁ _ _ _ hD i j
  have h3 : d₁ ∣ (g : ℤ) := by
    rw [hg]
    have ha : d₁ ∣ ((Int.gcd (A 0 0) (A 0 1) : ℕ) : ℤ) := Int.dvd_coe_gcd (h2 0 0) (h2 0 1)
    have hb : d₁ ∣ ((Int.gcd (A 1 0) (A 1 1) : ℕ) : ℤ) := Int.dvd_coe_gcd (h2 1 0) (h2 1 1)
    have := Int.dvd_coe_gcd ha hb
    rwa [Int.gcd_natCast_natCast] at this
  refine ⟨?_, ?_⟩
  · have e := Int.natAbs_eq_of_dvd_dvd h3 h1
    simpa using e
  · have hdet := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
    rw [← hdet, Int.natAbs_mul, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp hU,
      Int.isUnit_iff_natAbs_eq.mp hV]
    simp

/-- ATG.17.X02: the invariant factors of `5 Q`, with the rows `(3, -4)` and `(4, 3)`, are `1` and
`25`: in every normal form of Smith with positive entries. -/
theorem invariant_factors_of_example (U V : Matrix (Fin 2) (Fin 2) ℤ) (hU : IsUnit U.det)
    (hV : IsUnit V.det) (d₁ d₂ : ℤ) (h1 : 0 < d₁) (h2 : 0 < d₂)
    (h : U * !![3, -4; 4, 3] * V = Matrix.diagonal ![d₁, d₂]) (hd : d₁ ∣ d₂) :
    d₁ = 1 ∧ d₂ = 25 := by
  obtain ⟨e1, e2⟩ := invariant_factors_two_rows _ U V hU hV d₁ d₂ h hd
  have e1' : d₁.natAbs = 1 := by rw [e1]; simp; decide
  have hd1 : d₁ = 1 := by omega
  subst hd1
  refine ⟨rfl, ?_⟩
  have : (!![3, -4; 4, 3] : Matrix (Fin 2) (Fin 2) ℤ).det = 25 := by
    rw [Matrix.det_fin_two]; simp
  rw [this] at e2
  simp at e2
  omega

/-- ATG.17.X03: for `n = 5k + 2` the invariant factors of `M_n`, in every normal form of Smith with
positive entries, are the greatest common divisor of `n² - 1` and `2n` and the quotient of the
determinant by it; these are the hypotheses under which `rotation_family_exponents` gives the exponents
at five. -/
theorem rotation_family_invariant_factors (k : ℤ) (U V : Matrix (Fin 2) (Fin 2) ℤ)
    (hU : IsUnit U.det) (hV : IsUnit V.det) (d₁ d₂ : ℤ) (h1 : 0 < d₁) (h2 : 0 < d₂)
    (h : U * !![(5 * k + 2) ^ 2 - 1, -(2 * (5 * k + 2)); 2 * (5 * k + 2), (5 * k + 2) ^ 2 - 1] * V
      = Matrix.diagonal ![d₁, d₂]) (hd : d₁ ∣ d₂) :
    d₁ = Int.gcd ((5 * k + 2) ^ 2 - 1) (2 * (5 * k + 2)) ∧
    d₁ * d₂ = (!![(5 * k + 2) ^ 2 - 1, -(2 * (5 * k + 2)); 2 * (5 * k + 2), (5 * k + 2) ^ 2 - 1]
      : Matrix (Fin 2) (Fin 2) ℤ).det := by
  obtain ⟨e1, e2⟩ := invariant_factors_two_rows _ U V hU hV d₁ d₂ h hd
  constructor
  · have e : (d₁.natAbs : ℤ) = d₁ := Int.natAbs_of_nonneg h1.le
    rw [← e, e1]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.gcd_neg]
    rw [Int.gcd_comm (2 * (5 * k + 2)), Nat.gcd_self]
  · have hpos : 0 ≤ (!![(5 * k + 2) ^ 2 - 1, -(2 * (5 * k + 2)); 2 * (5 * k + 2), (5 * k + 2) ^ 2 - 1]
        : Matrix (Fin 2) (Fin 2) ℤ).det := by
      rw [Matrix.det_fin_two]; simp; nlinarith [sq_nonneg ((5 * k + 2) ^ 2 - 1), sq_nonneg (5 * k + 2)]
    have hp : 0 ≤ d₁ * d₂ := (mul_pos h1 h2).le
    rw [← Int.natAbs_of_nonneg hp, ← Int.natAbs_of_nonneg hpos, e2]

/-- ATG.17.X02, ATG.17.X03, the value of the gap from the exponents: for a matrix of rank two at unit
separation whose invariant factors `d₁`, `d₂` have at the prime `p` the exponents `0` and `e`, and
whose entries have the largest absolute value one at `p`, the gap
`H + λ log F_p - P_{p,λ}`, with `H = log 2` and `P_{p,λ} = log (|d₁|_p^λ + |d₂|_p^λ)`, is
`log (2 / (1 + p^{-eλ}))`. For `5 Q` the exponent is `2`, for `M_n` it is `2 r_n`. -/
theorem gap_from_exponents (p : ℕ) [Fact p.Prime] (d₁ d₂ : ℤ) (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (e : ℕ) (h1 : padicValInt p d₁ = 0) (h2 : padicValInt p d₂ = e) (l : ℝ) :
    Real.log 2 + l * Real.log 1
        - Real.log (((padicNorm p d₁ : ℚ) : ℝ) ^ l + ((padicNorm p d₂ : ℚ) : ℝ) ^ l)
      = Real.log (2 / (1 + (p : ℝ) ^ (-((e : ℝ) * l)))) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have n1 : ((padicNorm p d₁ : ℚ) : ℝ) = 1 := by
    rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hd₁)]
    have : padicValRat p (d₁ : ℚ) = 0 := by rw [padicValRat.of_int, h1]; simp
    rw [this]; simp
  have n2 : ((padicNorm p d₂ : ℚ) : ℝ) = (p : ℝ) ^ (-(e : ℝ)) := by
    rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hd₂)]
    have : padicValRat p (d₂ : ℚ) = e := by rw [padicValRat.of_int, h2]
    rw [this]
    push_cast
    rw [← Real.rpow_intCast]
    push_cast; rfl
  rw [n1, n2, Real.one_rpow, Real.log_one, mul_zero, add_zero, ← Real.rpow_mul hp.le,
    ← Real.log_div (by norm_num) (by positivity)]
  rw [neg_mul]

/-! ## ATG.10.D01, ATG.10.C01 (1), ATG.10.T04: a lattice is the set of the labels unchanged by its returns -/

section Returns

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- ATG.10.D01, and the step of ATG.10.C01 (1): a lattice `H` of labels in `ℤ^r` consists of exactly
the labels that are unchanged by every turn that leaves all labels of `H` unchanged. The characters of
the quotient by `H` separate its elements. -/
theorem lattice_eq_labels_unchanged_by_returns (H : AddSubgroup (ι → ℤ)) (n : ι → ℤ) :
    (∀ θ : ι → ℝ, (∀ m ∈ H, ManyLabels.Fixes θ m) → ManyLabels.Fixes θ n) ↔ n ∈ H := by
  constructor
  · intro h
    by_contra hn
    have hne : (QuotientAddGroup.mk' H n) ≠ 0 := by
      rw [Ne, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; exact hn
    obtain ⟨c, hc⟩ : ∃ c : ((ι → ℤ) ⧸ H) →+ AddCircle (1 : ℚ), c (QuotientAddGroup.mk' H n) ≠ 0 :=
      CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
    set φ : (ι → ℤ) →+ AddCircle (1 : ℚ) := c.comp (QuotientAddGroup.mk' H) with hφ
    have hφH : ∀ m ∈ H, φ m = 0 := fun m hm => by
      have : QuotientAddGroup.mk' H m = 0 := by
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; exact hm
      rw [hφ, AddMonoidHom.comp_apply, this, map_zero]
    have hφn : φ n ≠ 0 := hc
    choose q hq using fun i : ι =>
      QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℚ)) (φ (Pi.single i 1))
    have hval : ∀ m : ι → ℤ, φ m = ((∑ i, (m i : ℚ) * q i : ℚ) : AddCircle (1 : ℚ)) := by
      intro m
      have hm : m = ∑ i, m i • (Pi.single i 1 : ι → ℤ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hm]
      change _ = QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) (∑ i, (m i : ℚ) * q i)
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, ← hq i, ← zsmul_eq_mul, map_zsmul]
      rfl
    have hint : ∀ m : ι → ℤ, φ m = 0 ↔ ManyLabels.Fixes (fun i => (q i : ℝ)) m := by
      intro m
      rw [hval, AddCircle.coe_eq_zero_iff]
      unfold ManyLabels.Fixes
      refine exists_congr fun k => ?_
      rw [zsmul_eq_mul, mul_one]
      constructor
      · intro e
        have := congrArg (Rat.cast : ℚ → ℝ) e
        push_cast at this
        exact this.symm
      · intro e
        have : ((∑ i, (m i : ℚ) * q i : ℚ) : ℝ) = ((k : ℚ) : ℝ) := by push_cast; exact e
        exact (Rat.cast_injective this).symm
    exact hφn ((hint n).mpr (h _ fun m hm => (hint m).mp (hφH m hm)))
  · intro hn θ h
    exact h n hn

/-- ATG.10.C01 (1): the labels that are unchanged by every turn that leaves unchanged both the pump,
with the lattice `G`, and the material, with the lattice `M`, are exactly those of `G + M`. -/
theorem labels_trivial_on_common_returns (G M : AddSubgroup (ι → ℤ)) (n : ι → ℤ) :
    (∀ θ : ι → ℝ, (∀ m ∈ G, ManyLabels.Fixes θ m) → (∀ m ∈ M, ManyLabels.Fixes θ m) →
      ManyLabels.Fixes θ n) ↔ n ∈ G ⊔ M := by
  rw [← lattice_eq_labels_unchanged_by_returns]
  constructor
  · intro h θ hθ
    exact h θ (fun m hm => hθ m (AddSubgroup.mem_sup_left hm))
      (fun m hm => hθ m (AddSubgroup.mem_sup_right hm))
  · intro h θ hG hM
    refine h θ fun m hm => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hm
    exact (ManyLabels.fixed θ).add_mem (hG a ha) (hM b hb)

/-- ATG.10.T04, the containment: the lattice of a material that has the operation `θ₀` among its
returns is contained in the lattice of the labels unchanged by `θ₀`; and it is equal to it when the
operation generates all returns of the material, every return being a whole multiple of `θ₀` up to
whole turns. -/
theorem lattice_of_operation (M : AddSubgroup (ι → ℤ)) (θ₀ : ι → ℝ)
    (h0 : ∀ m ∈ M, ManyLabels.Fixes θ₀ m) :
    (∀ n ∈ M, ManyLabels.Fixes θ₀ n) ∧
    ((∀ θ : ι → ℝ, (∀ m ∈ M, ManyLabels.Fixes θ m) →
        ∃ (k : ℤ) (z : ι → ℤ), θ = fun i => (k : ℝ) * θ₀ i + z i) →
      ∀ n, ManyLabels.Fixes θ₀ n ↔ n ∈ M) := by
  refine ⟨h0, fun hgen n => ⟨fun hn => ?_, h0 n⟩⟩
  rw [← lattice_eq_labels_unchanged_by_returns]
  intro θ hθ
  obtain ⟨k, z, rfl⟩ := hgen θ hθ
  obtain ⟨a, ha⟩ := hn
  refine ⟨k * a + ∑ i, n i * z i, ?_⟩
  push_cast
  rw [← ha, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end Returns

/-! ## ATG.15.T01: the monotonicity up to the boundary -/

/-- ATG.15.T01: for `p_G ≥ 0` the entropy over the main fraction, in natural logarithms, does not
decrease in `p_L` on the whole range `0 ≤ p_L < 1 - p_G`, the boundary `p_L = 0` and the case
`p_G = 0` included; and likewise in `p_G` for fixed `p_L ≥ 0`. -/
theorem entropy_ratio_monotone (q : ℝ) (hq : 0 ≤ q) :
    MonotoneOn (fun x => (Real.negMulLog x + Real.negMulLog q + Real.negMulLog (1 - x - q))
      / (1 - x - q)) (Set.Ico 0 (1 - q)) ∧
    MonotoneOn (fun y => (Real.negMulLog q + Real.negMulLog y + Real.negMulLog (1 - q - y))
      / (1 - q - y)) (Set.Ico 0 (1 - q)) := by
  have h1 : MonotoneOn (fun x => (Real.negMulLog x + Real.negMulLog q + Real.negMulLog (1 - x - q))
      / (1 - x - q)) (Set.Ico 0 (1 - q)) := by
    have c1 : Continuous fun x : ℝ => 1 - x - q := (continuous_const.sub continuous_id).sub continuous_const
    have cn : Continuous fun x : ℝ => Real.negMulLog x + Real.negMulLog q + Real.negMulLog (1 - x - q) :=
      (Real.continuous_negMulLog.add continuous_const).add (Real.continuous_negMulLog.comp c1)
    have hd : ∀ x ∈ Set.Ioo (0 : ℝ) (1 - q), HasDerivAt
        (fun x => (Real.negMulLog x + Real.negMulLog q + Real.negMulLog (1 - x - q)) / (1 - x - q))
        ((-(1 - q) * Real.log x + Real.negMulLog q) / (1 - x - q) ^ 2) x := fun x hx =>
      entropy_ratio_deriv x q hx.1 (by linarith [hx.2])
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (1 - q))
    · exact cn.continuousOn.div c1.continuousOn fun x hx => by
        have := hx.2
        exact ne_of_gt (by linarith)
    · rw [interior_Ico]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro x hx
      rw [(hd x hx).deriv]
      exact entropy_ratio_deriv_nonneg x q hx.1 hq (by linarith [hx.2])
  refine ⟨h1, ?_⟩
  have e : (fun y => (Real.negMulLog q + Real.negMulLog y + Real.negMulLog (1 - q - y)) / (1 - q - y))
      = fun x => (Real.negMulLog x + Real.negMulLog q + Real.negMulLog (1 - x - q)) / (1 - x - q) := by
    funext y
    rw [add_comm (Real.negMulLog q), sub_right_comm]
  rw [e]; exact h1

/-! ## ATG.03.C05 (2): the weights of an exactly periodic distribution are positive -/

/-- ATG.03.C05 (2): with positive rates, a distribution (weights that are not negative and add to one)
that follows the equation of the rates and is exactly periodic has positive weights at every time. -/
theorem periodic_distribution_positive {ι : Type*} [Fintype ι] (W : ι → ι → ℝ)
    (hW : ∀ i j, 0 < W i j) (p : ℝ → ι → ℝ)
    (hp : ∀ t i, 0 ≤ p t i) (hsum : ∀ t, ∑ i, p t i = 1)
    (hrate : ∀ t i, HasDerivAt (fun s => p s i) (∑ j, (W i j * p t j - W j i * p t i)) t)
    {T : ℝ} (hT : 0 < T) (hper : ∀ t, p (t + T) = p t) : ∀ t i, 0 < p t i := by
  intro t0 i
  by_contra hneg
  have h0 : p t0 i = 0 := le_antisymm (not_lt.mp hneg) (hp t0 i)
  set lam : ℝ := ∑ j, W j i with hlam
  have hrate' : ∀ t, HasDerivAt (fun s => p s i) (∑ j, W i j * p t j - lam * p t i) t := by
    intro t
    have := hrate t i
    rwa [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
  -- `e^{lam s} p_i(s)` does not decrease
  have hg : ∀ t, HasDerivAt (fun s => Real.exp (lam * s) * p s i)
      (Real.exp (lam * t) * ∑ j, W i j * p t j) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (lam * s)) (Real.exp (lam * t) * lam) t := by
      simpa using ((hasDerivAt_id t).const_mul lam).exp
    have := h1.mul (hrate' t)
    convert this using 1
    ring
  have hmono : Monotone (fun s => Real.exp (lam * s) * p s i) := by
    refine monotone_of_deriv_nonneg (fun t => (hg t).differentiableAt) fun t => ?_
    rw [(hg t).deriv]
    exact mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun j _ => mul_nonneg (hW i j).le (hp t j))
  have hbefore : ∀ s, s ≤ t0 → p s i = 0 := by
    intro s hs
    have h1 := hmono hs
    simp only [h0, mul_zero] at h1
    have h2 : 0 ≤ Real.exp (lam * s) * p s i := mul_nonneg (Real.exp_pos _).le (hp s i)
    have h3 : Real.exp (lam * s) * p s i = 0 := le_antisymm h1 h2
    rcases mul_eq_zero.mp h3 with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · exact h
  have hperN : ∀ (n : ℕ) (t : ℝ), p (t + n * T) = p t := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have : t + ((n + 1 : ℕ) : ℝ) * T = (t + n * T) + T := by push_cast; ring
      rw [this, hper, ih]
  have hall : ∀ s, p s i = 0 := by
    intro s
    obtain ⟨n, hn⟩ := exists_nat_ge ((s - t0) / T)
    have hle : s - n * T ≤ t0 := by
      have := (div_le_iff₀ hT).mp hn
      linarith
    have := hperN n (s - n * T)
    rw [sub_add_cancel] at this
    rw [this]; exact hbefore _ hle
  have hzero : ∑ j, W i j * p t0 j - lam * p t0 i = 0 := by
    have hc : HasDerivAt (fun s => p s i) 0 t0 := by
      have : (fun s => p s i) = fun _ => (0 : ℝ) := funext hall
      rw [this]; exact hasDerivAt_const t0 0
    exact (hrate' t0).unique hc
  rw [h0, mul_zero, sub_zero] at hzero
  have hj : ∀ j, p t0 j = 0 := by
    intro j
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => mul_nonneg (hW i j).le (hp t0 j))).mp hzero j (Finset.mem_univ j)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hW i j).ne'
    · exact h
  have := hsum t0
  simp [hj] at this

/-- ATG.03.C05 (2), as worded: with fixed levels, positive rates and detailed balance, a distribution
that follows the equation of the rates and is exactly periodic is the equilibrium, the Gibbs weights,
at every time. The weights are only supposed not negative. -/
theorem periodic_distribution_is_equilibrium {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (E : ι → ℝ)
    (β : ℝ) (hW : ∀ i j, 0 < W i j)
    (hdb : ∀ i j, W i j * Real.exp (-β * E j) = W j i * Real.exp (-β * E i)) (p : ℝ → ι → ℝ)
    (hp : ∀ t i, 0 ≤ p t i) (hsum : ∀ t, ∑ i, p t i = 1)
    (hrate : ∀ t i, HasDerivAt (fun s => p s i) (∑ j, (W i j * p t j - W j i * p t i)) t)
    {T : ℝ} (hT : 0 < T) (hper : ∀ t, p (t + T) = p t) :
    ∀ t i, p t i = Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j) :=
  periodic_distribution_is_gibbs W E β hW
    (fun i j => PhaseOne.CoverageClassicalFurther.detailed_balance_log_form _ _ _ _ β (hW i j)
      (hW j i) (hdb i j))
    p (periodic_distribution_positive W hW p hp hsum hrate hT hper) hsum hrate hT hper

/-! ## ATG.04.C07: the charge carried after whole periods -/

/-- ATG.04.C07: when the flux has grown by `m` periods, the counts `N` with `K N = m t` carry the
charge `e t·N = e m tᵀK⁻¹t`; so the conductance in the units `e²/h` is `n/m` when `n` charges have
crossed after `m` periods. -/
theorem charge_carried_after_periods {n : Type*} [Fintype n] [DecidableEq n] (K : Matrix n n ℤ)
    (hK : K.det ≠ 0) (t : n → ℤ) (m : ℚ) (N : n → ℚ)
    (hN : ChargeArithmetic.rat K *ᵥ N = m • ChargeArithmetic.ratv t) :
    ChargeArithmetic.ratv t ⬝ᵥ N = m * ChargeArithmetic.pairing K t t ∧
      ∀ c : ℚ, m ≠ 0 → ChargeArithmetic.ratv t ⬝ᵥ N = c → ChargeArithmetic.pairing K t t = c / m := by
  have hN' : N = m • ((ChargeArithmetic.rat K)⁻¹ *ᵥ ChargeArithmetic.ratv t) := by
    have := congrArg (fun v => (ChargeArithmetic.rat K)⁻¹ *ᵥ v) hN
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_smul] at this
    rwa [Matrix.nonsing_inv_mul _ (ChargeArithmetic.isUnit_rat hK), Matrix.one_mulVec] at this
  have h1 : ChargeArithmetic.ratv t ⬝ᵥ N = m * ChargeArithmetic.pairing K t t := by
    rw [hN', dotProduct_smul, smul_eq_mul]; rfl
  refine ⟨h1, fun c hm hc => ?_⟩
  rw [h1] at hc
  rw [← hc]; field_simp

/-! ## ATG.03.C06 (3), (4): the period of the ray, and the loss of the encoding -/

/-- ATG.03.C06 (3): the ray of the solution, with the components `cos θ` and `-i sin θ`, `θ = ω t`,
returns after half a turn of `θ`, the vector changing its sign, and after no smaller positive step: so
the least period of the ray is `π/ω`. -/
theorem ray_least_period :
    (∀ θ : ℝ, Real.cos (θ + Real.pi) = -Real.cos θ ∧ Real.sin (θ + Real.pi) = -Real.sin θ) ∧
    ∀ τ : ℝ, 0 < τ → τ < Real.pi →
      ¬ ∃ c : ℂ, ∀ θ : ℝ, (Real.cos (θ + τ) : ℂ) = c * Real.cos θ ∧
        -Complex.I * (Real.sin (θ + τ) : ℂ) = c * (-Complex.I * Real.sin θ) := by
  refine ⟨fun θ => ⟨Real.cos_add_pi θ, Real.sin_add_pi θ⟩, ?_⟩
  rintro τ h0 h1 ⟨c, hc⟩
  have h := (hc 0).2
  simp only [zero_add, Real.sin_zero, Complex.ofReal_zero, mul_zero] at h
  have hs : Real.sin τ = 0 := by
    have : (Real.sin τ : ℂ) = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' (neg_ne_zero.mpr Complex.I_ne_zero)
      · exact h'
    exact_mod_cast this
  exact (Real.sin_pos_of_pos_of_lt_pi h0 h1).ne' hs

/-- ATG.03.C06 (4), ATG.01.X02: the loss of the encoding `diag (1, 2)`. Its invariant factors are `1`
and `2`; with `H = log 2` and `P_{p,λ} = log (|1|_p^λ + |2|_p^λ)` (ATG.02.T05) the loss `H - P_{p,λ}`
at the prime two is `log (2 / (1 + 2^{-λ}))`, the function `lossTwo`, which is positive at every scale
`λ > 0`; at every other prime it is zero, as it is at every prime for the identity. -/
theorem loss_of_diag_one_two (l : ℝ) :
    Real.log 2 - Real.log (((padicNorm 2 1 : ℚ) : ℝ) ^ l + ((padicNorm 2 2 : ℚ) : ℝ) ^ l)
      = lossTwo l ∧
    (0 < l → 0 < lossTwo l) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 →
      Real.log 2 - Real.log (((padicNorm p 1 : ℚ) : ℝ) ^ l + ((padicNorm p 2 : ℚ) : ℝ) ^ l) = 0) ∧
    ∀ p : ℕ, p.Prime →
      Real.log 2 - Real.log (((padicNorm p 1 : ℚ) : ℝ) ^ l + ((padicNorm p 1 : ℚ) : ℝ) ^ l) = 0 := by
  have one : ∀ p : ℕ, ((padicNorm p 1 : ℚ) : ℝ) ^ l = 1 := fun p => by simp
  refine ⟨?_, fun hl => ?_, fun p hp hp2 => ?_, fun p hp => ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have h2 : ((padicNorm 2 2 : ℚ) : ℝ) = (2 : ℝ)⁻¹ := by
      have := padicNorm.padicNorm_p (p := 2) (by norm_num)
      rw [show ((2 : ℕ) : ℚ) = 2 by norm_num] at this
      rw [this]; norm_num
    rw [one, h2, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.log_div (by norm_num) (by positivity)]
    rfl
  · unfold lossTwo
    apply Real.log_pos
    have : (2 : ℝ) ^ (-l) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    rw [lt_div_iff₀ (by positivity)]
    linarith
  · have : Fact p.Prime := ⟨hp⟩
    have h2 : ((padicNorm p 2 : ℚ) : ℝ) = 1 := by
      have : padicNorm p ((2 : ℕ) : ℚ) = 1 := by
        refine (padicNorm.nat_eq_one_iff 2).mpr fun hd => ?_
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
      rw [show ((2 : ℕ) : ℚ) = 2 by norm_num] at this
      rw [this]; norm_num
    rw [one, h2, Real.one_rpow]
    norm_num
  · rw [one]; norm_num

/-! ## ATG.08.C04 (3): a closed scale direction -/

/-- ATG.08.C04 (3): a field that returns after the length `L` of a closed scale direction has an
advance `κ` along the scale in `2π ℤ / L`; and where the third part has a share along the place, which
is `κ² / (q² + κ²)`, its rate `√(q² + κ²)` is at least `2π / L`. -/
theorem closed_scale_third_part {L : ℝ} (hL : 0 < L) (q κ : ℝ) :
    (Complex.exp (Complex.I * κ * L) = 1 ↔ ∃ j : ℤ, κ = 2 * Real.pi * j / L) ∧
    ((∃ j : ℤ, κ = 2 * Real.pi * j / L) → κ ^ 2 / (q ^ 2 + κ ^ 2) ≠ 0 →
      2 * Real.pi / L ≤ √(q ^ 2 + κ ^ 2)) := by
  constructor
  · rw [Complex.exp_eq_one_iff]
    refine exists_congr fun j => ?_
    constructor
    · intro h
      have h' : ((κ * L : ℝ) : ℂ) * Complex.I = ((j * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; linear_combination h
      have h2 : κ * L = j * (2 * Real.pi) := by
        exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h'
      field_simp; linarith
    · intro h
      have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      rw [h]; push_cast; field_simp
  · rintro ⟨j, hj⟩ hshare
    have hκ : κ ≠ 0 := by
      intro h; apply hshare; rw [h]; simp
    have hj0 : j ≠ 0 := by
      intro h; apply hκ; rw [hj, h]; simp
    have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by
      have : (1 : ℤ) ≤ |j| := Int.one_le_abs hj0
      exact_mod_cast this
    have habs : 2 * Real.pi / L ≤ |κ| := by
      rw [hj, abs_div, abs_mul, abs_mul, abs_of_pos hL, abs_of_pos Real.pi_pos,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : 2 * Real.pi ≤ 2 * Real.pi * |(j : ℝ)| := by nlinarith [Real.pi_pos]
      gcongr
    calc 2 * Real.pi / L ≤ |κ| := habs
      _ = √(κ ^ 2) := (Real.sqrt_sq_eq_abs κ).symm
      _ ≤ √(q ^ 2 + κ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q])

/-! ## ATG.10.T03: the returns of a pattern with a defect, and the total labels -/

/-- ATG.10.T03 (1), the count of the returns: the change `d (k - c) / k` of the orientation is a
multiple of `1/k` exactly when `d (k - c)` is an integer; for `c ≠ k` these turns are the multiples of
`1 / |k - c|`, so that the pattern has the order `|k - c|`; for `c = k` every turn is a return. -/
theorem defect_returns (k c : ℤ) (hk : k ≠ 0) (d : ℝ) :
    ((∃ j : ℤ, d * ((k : ℝ) - c) / k = j * (1 / (k : ℝ))) ↔ ∃ j : ℤ, d * ((k : ℝ) - c) = j) ∧
    (c ≠ k → ((∃ j : ℤ, d * ((k : ℝ) - c) = j) ↔ ∃ j : ℤ, d = j / (|k - c| : ℤ))) ∧
    (c = k → ∃ j : ℤ, d * ((k : ℝ) - c) = j) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  refine ⟨exists_congr fun j => ?_, fun hc => ?_, fun hc => ⟨0, by simp [hc]⟩⟩
  · constructor
    · intro h; field_simp at h; linarith
    · intro h; field_simp; linarith
  · have hkc : k - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    have habs : ((|k - c| : ℤ) : ℝ) ≠ 0 := by exact_mod_cast abs_ne_zero.mpr hkc
    rcases abs_choice (k - c) with h | h
    · rw [h]
      have e : ((k - c : ℤ) : ℝ) = (k : ℝ) - c := by push_cast; ring
      rw [e]
      have hne : (k : ℝ) - c ≠ 0 := by rw [← e]; exact_mod_cast hkc
      refine exists_congr fun j => ?_
      constructor
      · intro hj; field_simp; linarith
      · intro hj; rw [hj]; field_simp
    · rw [h]
      have e : ((-(k - c) : ℤ) : ℝ) = -((k : ℝ) - c) := by push_cast; ring
      rw [e]
      have hne : (k : ℝ) - c ≠ 0 := by
        have : ((k - c : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hkc
        push_cast at this; exact this
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨-j, ?_⟩
        push_cast; field_simp; linarith
      · rintro ⟨j, hj⟩
        refine ⟨-j, ?_⟩
        rw [hj]; push_cast; field_simp

/-- ATG.10.T03 (2): for a pattern of the order `|k - c|`, with the lattice `(k - c) ℤ` of the total
label, light with the total label `j` gives at the order `h` only the total labels `j'` with
`j' ≡ h j` modulo `|k - c|`; for `c = k`, `j' = h j`. -/
theorem defect_total_labels (k c h j j' : ℤ) :
    (LightInMaterials.Allowed (AddSubgroup.zmultiples (k - c)) (h * j) j' ↔
      j' ≡ h * j [ZMOD |k - c|]) ∧
    (c = k → (LightInMaterials.Allowed (AddSubgroup.zmultiples (k - c)) (h * j) j' ↔ j' = h * j)) := by
  have key : LightInMaterials.Allowed (AddSubgroup.zmultiples (k - c)) (h * j) j' ↔
      (k - c) ∣ h * j - j' := by
    unfold LightInMaterials.Allowed
    rw [Int.mem_zmultiples_iff]
  refine ⟨?_, fun hc => ?_⟩
  · rw [key, Int.modEq_iff_dvd, abs_dvd]
  · rw [key, hc, sub_self, zero_dvd_iff, sub_eq_zero, eq_comm]

/-! ## ATG.03.X02: a periodic level -/

/-- ATG.03.X02: in the branch `a ω = b k² + V` with a level `V` that varies periodically in time, the
rest energy, the frequency at the wave number zero, varies with the same period, while the inertia
`a² / (2b)` is the same at every time. -/
theorem periodic_level_constant_inertia (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (V : ℝ → ℝ) {τ : ℝ}
    (hV : Function.Periodic V τ) :
    Function.Periodic (fun t => (b * (0 : ℝ) ^ 2 + V t) / a) τ ∧
    ∀ t k : ℝ, HasDerivAt (fun κ : ℝ => (b * κ ^ 2 + V t) / a) (2 * b * k / a) k ∧
      HasDerivAt (fun κ : ℝ => 2 * b * κ / a) (2 * b / a) k ∧ a / (2 * b / a) = a ^ 2 / (2 * b) :=
  ⟨fun t => by simp only [hV t], fun t k =>
    AbstractPhysics.SpacetimePhysics.MassAndInertia.rest_level_carries_no_mass a b (V t) k ha hb⟩

/-! ## ATG.04.C02: the energies of a standing wave -/

/-- ATG.04.C02: the plane standing wave `E = E₀ cos kz cos ωt` along `x`, `B = (E₀/c) sin kz sin ωt`
along `y`, with `ω = c k`, satisfies the two evolution equations without sources (for these fields
`∂ₜB = -∂_z E` and `∂ₜE = -c² ∂_z B`); the planes `z = ± π/(2k)` are neighbouring nodal planes of
`E`; and with `ε = 1/(κ c²)` the electric energy `∫ (ε/2) E²` and the magnetic energy `∫ B²/(2κ)`
between them, for the unit of area, are `U cos² ωt` and `U sin² ωt` with `U = ε E₀² π / (4k)`; their
sum is `U` at every time. -/
theorem standing_wave_energies {E0 c k κ ω ε : ℝ} (hc : c ≠ 0) (hk : 0 < k) (hκ : κ ≠ 0)
    (hω : ω = c * k) (hε : ε = 1 / (κ * c ^ 2)) :
    (∀ z t : ℝ, ∃ dzE dzB : ℝ,
      HasDerivAt (fun y => E0 * Real.cos (k * y) * Real.cos (ω * t)) dzE z ∧
      HasDerivAt (fun y => E0 / c * Real.sin (k * y) * Real.sin (ω * t)) dzB z ∧
      HasDerivAt (fun s => E0 / c * Real.sin (k * z) * Real.sin (ω * s)) (-dzE) t ∧
      HasDerivAt (fun s => E0 * Real.cos (k * z) * Real.cos (ω * s)) (-(c ^ 2 * dzB)) t) ∧
    (∀ t : ℝ, E0 * Real.cos (k * (Real.pi / (2 * k))) * Real.cos (ω * t) = 0 ∧
      E0 * Real.cos (k * (-(Real.pi / (2 * k)))) * Real.cos (ω * t) = 0) ∧
    (∀ t : ℝ,
      ∫ z in (-(Real.pi / (2 * k)))..(Real.pi / (2 * k)),
          ε / 2 * (E0 * Real.cos (k * z) * Real.cos (ω * t)) ^ 2
        = ε * E0 ^ 2 * Real.pi / (4 * k) * Real.cos (ω * t) ^ 2 ∧
      ∫ z in (-(Real.pi / (2 * k)))..(Real.pi / (2 * k)),
          1 / (2 * κ) * (E0 / c * Real.sin (k * z) * Real.sin (ω * t)) ^ 2
        = ε * E0 ^ 2 * Real.pi / (4 * k) * Real.sin (ω * t) ^ 2 ∧
      ε * E0 ^ 2 * Real.pi / (4 * k) * Real.cos (ω * t) ^ 2
          + ε * E0 ^ 2 * Real.pi / (4 * k) * Real.sin (ω * t) ^ 2
        = ε * E0 ^ 2 * Real.pi / (4 * k)) := by
  have hk' : k ≠ 0 := hk.ne'
  have hcosd : ∀ a x : ℝ, HasDerivAt (fun y => Real.cos (a * y)) (-(a * Real.sin (a * x))) x := by
    intro a x
    have h := ((hasDerivAt_id' x).const_mul a).cos
    exact h.congr_deriv (by ring)
  have hsind : ∀ a x : ℝ, HasDerivAt (fun y => Real.sin (a * y)) (a * Real.cos (a * x)) x := by
    intro a x
    have h := ((hasDerivAt_id' x).const_mul a).sin
    exact h.congr_deriv (by ring)
  -- the two integrals over the space between the nodal planes
  have hcos : ∫ z in (-(Real.pi / (2 * k)))..(Real.pi / (2 * k)), Real.cos (k * z) ^ 2
      = Real.pi / (2 * k) := by
    have hd : ∀ x ∈ Set.uIcc (-(Real.pi / (2 * k))) (Real.pi / (2 * k)),
        HasDerivAt (fun y => y / 2 + Real.sin (2 * k * y) / (4 * k)) (Real.cos (k * x) ^ 2) x := by
      intro x _
      have h1 := ((hasDerivAt_id' x).div_const 2).add ((hsind (2 * k) x).div_const (4 * k))
      refine HasDerivAt.congr_deriv
        (h1 : HasDerivAt (fun y => y / 2 + Real.sin (2 * k * y) / (4 * k)) _ x) ?_
      rw [Real.cos_sq (k * x), show 2 * (k * x) = 2 * k * x by ring]
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun z : ℝ => Real.cos (k * z) ^ 2).intervalIntegrable _ _)]
    have e1 : 2 * k * (Real.pi / (2 * k)) = Real.pi := by field_simp
    have e2 : 2 * k * (-(Real.pi / (2 * k))) = -Real.pi := by field_simp
    rw [e1, e2, Real.sin_pi, Real.sin_neg, Real.sin_pi]
    ring
  have hsin : ∫ z in (-(Real.pi / (2 * k)))..(Real.pi / (2 * k)), Real.sin (k * z) ^ 2
      = Real.pi / (2 * k) := by
    have e : ∀ z : ℝ, Real.sin (k * z) ^ 2 = 1 - Real.cos (k * z) ^ 2 := fun z => by
      have := Real.sin_sq_add_cos_sq (k * z); linarith
    simp only [e]
    rw [intervalIntegral.integral_sub (by simp)
      ((by fun_prop : Continuous fun z : ℝ => Real.cos (k * z) ^ 2).intervalIntegrable _ _),
      hcos]
    simp
  refine ⟨fun z t => ?_, fun t => ?_, fun t => ⟨?_, ?_, ?_⟩⟩
  · refine ⟨E0 * -(k * Real.sin (k * z)) * Real.cos (ω * t),
      E0 / c * (k * Real.cos (k * z)) * Real.sin (ω * t), ?_, ?_, ?_, ?_⟩
    · exact ((hcosd k z).const_mul E0).mul_const _
    · exact ((hsind k z).const_mul (E0 / c)).mul_const _
    · have := (hsind ω t).const_mul (E0 / c * Real.sin (k * z))
      convert this using 1
      rw [hω]; field_simp
    · have := (hcosd ω t).const_mul (E0 * Real.cos (k * z))
      convert this using 1
      rw [hω]; field_simp
  · have e1 : k * (Real.pi / (2 * k)) = Real.pi / 2 := by field_simp
    have e2 : k * (-(Real.pi / (2 * k))) = -(Real.pi / 2) := by field_simp
    rw [e1, e2, Real.cos_neg, Real.cos_pi_div_two]
    simp
  · have e : ∀ z : ℝ, ε / 2 * (E0 * Real.cos (k * z) * Real.cos (ω * t)) ^ 2
        = (ε / 2 * E0 ^ 2 * Real.cos (ω * t) ^ 2) * Real.cos (k * z) ^ 2 := fun z => by ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, hcos]
    field_simp
    ring
  · have e : ∀ z : ℝ, 1 / (2 * κ) * (E0 / c * Real.sin (k * z) * Real.sin (ω * t)) ^ 2
        = (1 / (2 * κ) * (E0 / c) ^ 2 * Real.sin (ω * t) ^ 2) * Real.sin (k * z) ^ 2 := fun z => by
      ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, hsin, hε]
    field_simp
    ring
  · have := Real.sin_sq_add_cos_sq (ω * t)
    linear_combination (ε * E0 ^ 2 * Real.pi / (4 * k)) * this

/-! ## ATG.04.T01: the relation applied twice -/

/-- ATG.04.T01, the relation applied twice, for fields of one wave vector: for `F = a(t) e^{i k·x}`
the curl is `i k × a` and the divergence `i k·a`, so that the relation `i ∂ₜF = c ∇×F` is
`ȧ = c k × a`. With `k·a = 0` the second rate of `a` is `-c² (k·k) a`, which is `c² ∇²F` for this
field: the wave equation. (A special case: one wave vector; a general field is a superposition, which
is not treated here.) -/
theorem wave_equation_one_wave_vector (c : ℂ) (k : Fin 3 → ℂ) (a : ℝ → Fin 3 → ℂ)
    (hrel : ∀ t, HasDerivAt a (c • (k ⨯₃ a t)) t) (hdiv : ∀ t, k ⬝ᵥ a t = 0) :
    ∀ t, HasDerivAt (fun s => c • (k ⨯₃ a s)) (-(c ^ 2 * (k ⬝ᵥ k)) • a t) t := by
  intro t
  have hcomp : ∀ i, HasDerivAt (fun s => a s i) ((c • (k ⨯₃ a t)) i) t :=
    fun i => (hasDerivAt_pi.mp (hrel t)) i
  have hd := hdiv t
  simp only [dotProduct, Fin.sum_univ_three] at hd
  rw [hasDerivAt_pi]
  intro i
  have h0 := hcomp 0
  have h1 := hcomp 1
  have h2 := hcomp 2
  simp only [cross_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  match i with
  | 0 =>
    have key := ((h2.const_mul (k 1)).sub (h1.const_mul (k 2))).const_mul c
    simp only [cross_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, dotProduct,
      Fin.sum_univ_three]
    refine HasDerivAt.congr_deriv key ?_
    linear_combination (c ^ 2 * k 0) * hd
  | 1 =>
    have key := ((h0.const_mul (k 2)).sub (h2.const_mul (k 0))).const_mul c
    simp only [cross_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, dotProduct,
      Fin.sum_univ_three]
    refine HasDerivAt.congr_deriv key ?_
    linear_combination (c ^ 2 * k 1) * hd
  | 2 =>
    have key := ((h1.const_mul (k 0)).sub (h0.const_mul (k 1))).const_mul c
    simp only [cross_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, dotProduct,
      Fin.sum_univ_three]
    refine HasDerivAt.congr_deriv key ?_
    linear_combination (c ^ 2 * k 2) * hd

/-! ## ATG.07.T02 (5): a composite, for several turns at once -/

/-- ATG.07.T02 (5), for several turns at once: a composite of parts with the labels `n₁, …, n_k` in
`ℤ^r`, on every factor of which the turn acts, is multiplied by the factor of the one label
`n₁ + … + n_k`. -/
theorem composite_has_sum_of_labels {ι κ : Type*} [Fintype ι] (s : Finset κ) (n : κ → ι → ℤ)
    (θ : ι → ℝ) : ∏ j ∈ s, turnFactor (n j) θ = turnFactor (∑ j ∈ s, n j) θ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [turnFactor]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    unfold turnFactor
    rw [← Complex.exp_add]
    congr 1
    simp only [Pi.add_apply]
    push_cast
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

/-! ## ATG.02.T05: the lower bound -/

/-- ATG.02.T05, the lower bound `0 ≤ H - P_{p,λ}`: for invariant factors with the exponents `v j ≥ 0`
at the prime `p`, so that `|d_j|_p^λ = p^{-λ v_j} ≤ 1` at a scale `λ ≥ 0`, the sum of the `r` sizes
is at most `r`. -/
theorem local_loss_nonneg {r : ℕ} (hr : 0 < r) (p : ℕ) (hp : 1 < p) {l : ℝ} (hl : 0 ≤ l)
    (v : Fin r → ℕ) : 0 ≤ Real.log r - Real.log (∑ j, (p : ℝ) ^ (-(l * v j))) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp
  have hterm : ∀ j, (p : ℝ) ^ (-(l * v j)) ≤ 1 := fun j =>
    Real.rpow_le_one_of_one_le_of_nonpos hp'.le (by
      have : 0 ≤ l * (v j : ℝ) := mul_nonneg hl (Nat.cast_nonneg _)
      linarith)
  have hsum : ∑ j, (p : ℝ) ^ (-(l * v j)) ≤ r := by
    calc ∑ j, (p : ℝ) ^ (-(l * v j)) ≤ ∑ _j : Fin r, (1 : ℝ) := Finset.sum_le_sum fun j _ => hterm j
      _ = r := by simp
  have hpos : 0 < ∑ j, (p : ℝ) ^ (-(l * v j)) := by
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact Finset.sum_pos (fun j _ => Real.rpow_pos_of_pos (by linarith) _) Finset.univ_nonempty
  linarith [Real.log_le_log hpos hsum]

/-! ## ATG.10.C02: every odd power, steps upward and downward, the rank -/

/-- ATG.10.C02 (2): the integers `L_j` of a step with `b² = t b + 1`: `L₀ = 2`, `L₁ = t`,
`L_{j+2} = t L_{j+1} + L_j`. -/
def stepInteger (t : ℤ) : ℕ → ℤ
  | 0 => 2
  | 1 => t
  | (j + 2) => t * stepInteger t (j + 1) + stepInteger t j

/-- ATG.10.C02 (2): for a step with `b² = t b + 1`, `L_j = b^j + (-1/b)^j` is the integer
`stepInteger t j`, and `b^{2j} = L_j b^j - (-1)^j`. -/
theorem step_integer_powers (b : ℝ) (t : ℤ) (h : b ^ 2 = t * b + 1) (j : ℕ) :
    (stepInteger t j : ℝ) = b ^ j + (-1 / b) ^ j ∧
      b ^ (2 * j) = stepInteger t j * b ^ j - (-1) ^ j := by
  have hb : b ≠ 0 := by
    rintro rfl; norm_num at h
  have hc : -1 / b = t - b := by
    field_simp; linear_combination h
  have hL : ∀ j : ℕ, (stepInteger t j : ℝ) = b ^ j + (t - b) ^ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      match j with
      | 0 => simp [stepInteger]; norm_num
      | 1 => simp [stepInteger]
      | (j + 2) =>
        have h1 := ih (j + 1) (by omega)
        have h0 := ih j (by omega)
        simp only [stepInteger]
        push_cast
        rw [h1, h0]
        have hc2 : (t - b) ^ 2 = t * (t - b) + 1 := by linear_combination h
        have e1 : b ^ (j + 2) = t * b ^ (j + 1) + b ^ j := by
          rw [pow_add, h]; ring
        have e2 : ((t : ℝ) - b) ^ (j + 2) = t * (t - b) ^ (j + 1) + (t - b) ^ j := by
          rw [pow_add, hc2]; ring
        rw [e1, e2]; ring
  refine ⟨by rw [hL, hc], ?_⟩
  rw [hL]
  have hprod : b * (t - b) = -1 := by linear_combination -h
  have : (b * ((t : ℝ) - b)) ^ j = (-1) ^ j := by rw [hprod]
  rw [mul_pow] at this
  rw [← this]; ring

/-- ATG.10.C02 (2), every odd power and every step, upward and downward: the mismatch of the
conversion `w_n + t w_{n+1} → w_{n+2}` from the term `β w^j` of the advance, `j` odd, is
`(L_j - t) β w₀^j b^{jn+j}`, for every whole number `n` of steps. -/
theorem odd_power_mismatch (b w β : ℝ) (t : ℤ) (h : b ^ 2 = t * b + 1) {j : ℕ} (hj : Odd j)
    (n : ℤ) :
    β * (w * b ^ (n + 2)) ^ j - t * (β * (w * b ^ (n + 1)) ^ j) - β * (w * b ^ n) ^ j
      = (stepInteger t j - t) * (β * w ^ j) * b ^ (j * n + j) := by
  have hb : b ≠ 0 := by
    rintro rfl; norm_num at h
  have h2 := (step_integer_powers b t h j).2
  rw [hj.neg_one_pow] at h2
  have e2 : (b ^ (n + 2)) ^ j = b ^ ((j : ℤ) * n) * b ^ (2 * j) := by
    rw [← zpow_natCast (b ^ (n + 2)), ← _root_.zpow_mul, ← zpow_natCast b (2 * j), ← zpow_add₀ hb]
    congr 1; push_cast; ring
  have e1 : (b ^ (n + 1)) ^ j = b ^ ((j : ℤ) * n) * b ^ j := by
    rw [← zpow_natCast (b ^ (n + 1)), ← _root_.zpow_mul, ← zpow_natCast b j, ← zpow_add₀ hb]
    congr 1; ring
  have e0 : (b ^ n) ^ j = b ^ ((j : ℤ) * n) := by
    rw [← zpow_natCast (b ^ n), ← _root_.zpow_mul]
    congr 1; ring
  have e3 : b ^ ((j : ℤ) * n + j) = b ^ ((j : ℤ) * n) * b ^ j := by
    rw [zpow_add₀ hb, zpow_natCast]
  rw [mul_pow, mul_pow, mul_pow, e2, e1, e0, e3, h2]
  ring

/-- ATG.10.C02 (3): if the labels are closed under multiplication by the step `b` and contain the
constant `β w₀^j` of a term of the advance, `j` odd, the mismatch of every step, upward and downward,
is a label. -/
theorem mismatch_is_label_every_step (M : AddSubgroup ℝ) (b w β : ℝ) (t : ℤ)
    (h : b ^ 2 = t * b + 1) (hM : ∀ x ∈ M, b * x ∈ M) {j : ℕ} (hj : Odd j) (h0 : β * w ^ j ∈ M)
    (n : ℤ) :
    β * (w * b ^ (n + 2)) ^ j - t * (β * (w * b ^ (n + 1)) ^ j) - β * (w * b ^ n) ^ j ∈ M := by
  have hb : b ≠ 0 := by
    rintro rfl; norm_num at h
  have hinv := Chapter17Lemmas.closed_under_inverse M b t hb h hM
  have hpowN : ∀ (k : ℕ) (x : ℝ), x ∈ M → b ^ k * x ∈ M := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih => intro x hx; rw [pow_succ, mul_assoc]; exact ih _ (hM x hx)
  have hinvN : ∀ (k : ℕ) (x : ℝ), x ∈ M → b⁻¹ ^ k * x ∈ M := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih => intro x hx; rw [pow_succ, mul_assoc]; exact ih _ (hinv x hx)
  have hz : ∀ (z : ℤ) (x : ℝ), x ∈ M → b ^ z * x ∈ M := by
    intro z x hx
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · rw [zpow_natCast]; exact hpowN k x hx
    · rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]; exact hinvN k x hx
  rw [odd_power_mismatch b w β t h hj n]
  have hmem := M.zsmul_mem (hz ((j : ℤ) * n + j) _ h0) (stepInteger t j - t)
  convert hmem using 1
  rw [zsmul_eq_mul]; push_cast; ring

/-- ATG.10.C02 (4): a group of labels that contains a label `x ≠ 0` and is closed under
multiplication by `b` contains the labels `x, b x, …, b^{d-1} x`, which are independent over the
rational numbers, `d` the degree of `b`; so its rank is at least `d`. -/
theorem closed_labels_rank (M : AddSubgroup ℝ) (b : ℝ) (hM : ∀ x ∈ M, b * x ∈ M) {x : ℝ}
    (hx : x ∈ M) (hx0 : x ≠ 0) :
    (∀ i : Fin (minpoly ℚ b).natDegree, b ^ (i : ℕ) * x ∈ M) ∧
      LinearIndependent ℚ fun i : Fin (minpoly ℚ b).natDegree => b ^ (i : ℕ) * x := by
  constructor
  · intro i
    induction (i : ℕ) with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ', mul_assoc]; exact hM _ ih
  · have hli := linearIndependent_pow (K := ℚ) b
    have := hli.map' (LinearMap.mulRight ℚ x) (by
      rw [LinearMap.ker_eq_bot]
      intro u v huv
      simpa [hx0] using huv)
    simpa [Function.comp_def] using this

/-! ## ATG.10.C04: the silver ring, and the inequality for two lines -/

/-- ATG.10.C04: the norm `μ² - 2ν²` of a label `μ + ν√2` of the silver ring vanishes only for the
label zero, so that its size is at least one. -/
theorem silver_norm_ge_one (μ ν : ℤ) (h : ¬ (μ = 0 ∧ ν = 0)) : 1 ≤ |μ ^ 2 - 2 * ν ^ 2| := by
  have hne : μ ^ 2 - 2 * ν ^ 2 ≠ 0 := by
    intro h0
    by_cases hν : ν = 0
    · subst hν
      have : μ ^ 2 = 0 := by linarith
      exact h ⟨pow_eq_zero_iff (two_ne_zero) |>.mp this, rfl⟩
    · have hν' : (ν : ℝ) ≠ 0 := by exact_mod_cast hν
      have e : ((μ : ℝ) / ν) ^ 2 = 2 := by
        have : (μ : ℝ) ^ 2 = 2 * (ν : ℝ) ^ 2 := by
          have : μ ^ 2 = 2 * ν ^ 2 := by linarith
          exact_mod_cast this
        rw [div_pow, this]; field_simp
      have hs : √2 = |(μ : ℝ) / ν| := by
        rw [← e, Real.sqrt_sq_eq_abs]
      have hirr := irrational_sqrt_two
      rw [hs] at hirr
      apply hirr
      rcases abs_choice ((μ : ℝ) / ν) with h1 | h1
      · rw [h1]; exact ⟨(μ : ℚ) / ν, by push_cast; rfl⟩
      · rw [h1]; exact ⟨-((μ : ℚ) / ν), by push_cast; rfl⟩
  exact Int.one_le_abs hne

/-- ATG.10.C04, the inequality: let two lines have the labels `2π y₁/H`, `2π y₂/H`, with the
conjugates `y₁'`, `y₂'`, and the strengths `F_i = |sin z_i / z_i|`, `z_i = π W y_i'/H`, neither zero;
let `δ = 2π |y₁ - y₂| / H` be their distance, not zero, and `N = |(y₁ - y₂)(y₁' - y₂')|` the size of
the norm of the difference. Then `1/F₁ + 1/F₂ ≥ (2π² W / H²) N / δ`. For `(H, W) = (√5, τ)` the
constant is `2π²τ/5`, for `(2√2, √2)` it is `π²√2/4`. -/
theorem two_lines_bound {H W : ℝ} (hH : 0 < H) (hW : 0 < W) (y₁ y₂ y₁' y₂' : ℝ) (hy : y₁ ≠ y₂)
    (hF₁ : Real.sin (Real.pi * W * y₁' / H) / (Real.pi * W * y₁' / H) ≠ 0)
    (hF₂ : Real.sin (Real.pi * W * y₂' / H) / (Real.pi * W * y₂' / H) ≠ 0) :
    2 * Real.pi ^ 2 * W / H ^ 2 * (|(y₁ - y₂) * (y₁' - y₂')| / (2 * Real.pi * |y₁ - y₂| / H))
      ≤ 1 / |Real.sin (Real.pi * W * y₁' / H) / (Real.pi * W * y₁' / H)|
        + 1 / |Real.sin (Real.pi * W * y₂' / H) / (Real.pi * W * y₂' / H)| ∧
    2 * Real.pi ^ 2 * ((1 + √5) / 2) / √5 ^ 2 = 2 * Real.pi ^ 2 * ((1 + √5) / 2) / 5 ∧
    2 * Real.pi ^ 2 * √2 / (2 * √2) ^ 2 = Real.pi ^ 2 * √2 / 4 := by
  have key : ∀ z : ℝ, Real.sin z / z ≠ 0 → |z| ≤ 1 / |Real.sin z / z| := by
    intro z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hpos : 0 < |Real.sin z / z| := abs_pos.mpr hz
    rw [le_div_iff₀ hpos, abs_div, mul_div_cancel₀ _ (abs_ne_zero.mpr hz0)]
    exact Real.abs_sin_le_one z
  have hd : 0 < |y₁ - y₂| := abs_pos.mpr (sub_ne_zero.mpr hy)
  have hc : 0 < Real.pi * W / H := by positivity
  have h1 := key _ hF₁
  have h2 := key _ hF₂
  have e1 : |Real.pi * W * y₁' / H| = Real.pi * W / H * |y₁'| := by
    rw [show Real.pi * W * y₁' / H = Real.pi * W / H * y₁' by ring, abs_mul, abs_of_pos hc]
  have e2 : |Real.pi * W * y₂' / H| = Real.pi * W / H * |y₂'| := by
    rw [show Real.pi * W * y₂' / H = Real.pi * W / H * y₂' by ring, abs_mul, abs_of_pos hc]
  rw [e1] at h1
  rw [e2] at h2
  refine ⟨?_, ?_, ?_⟩
  · have htri : |y₁' - y₂'| ≤ |y₁'| + |y₂'| := abs_sub _ _
    have e : 2 * Real.pi ^ 2 * W / H ^ 2 * (|(y₁ - y₂) * (y₁' - y₂')| / (2 * Real.pi * |y₁ - y₂| / H))
        = Real.pi * W / H * |y₁' - y₂'| := by
      rw [abs_mul]; field_simp
    rw [e]
    calc Real.pi * W / H * |y₁' - y₂'| ≤ Real.pi * W / H * (|y₁'| + |y₂'|) :=
          mul_le_mul_of_nonneg_left htri hc.le
      _ = Real.pi * W / H * |y₁'| + Real.pi * W / H * |y₂'| := by ring
      _ ≤ _ := add_le_add h1 h2
  · rw [Real.sq_sqrt (by norm_num)]
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring

/-! ## ATG.10.C06: general paths, steps of both signs, the strengths -/

/-- ATG.10.C06 (1), general paths: along a path of multiplications of the rate by `r 0, r 1, …`,
with `w (i + 1) = r i * w i`, the mismatches `κ(w_{i+1}) - r_i κ(w_i)` of the conversions, each
multiplied by the product of the later factors, add to `κ(w_end)` less the product of all factors
times `κ(w_start)`, for any law of advance `κ`: the sum depends on the two ends only. -/
theorem mismatch_along_path (κ : ℝ → ℝ) (r w : ℕ → ℝ) (hw : ∀ i, w (i + 1) = r i * w i) (n : ℕ) :
    ∑ i ∈ Finset.range n, (∏ i' ∈ Finset.Ico (i + 1) n, r i') * (κ (w (i + 1)) - r i * κ (w i))
      = κ (w n) - (∏ i ∈ Finset.range n, r i) * κ (w 0) ∧
    w n = (∏ i ∈ Finset.range n, r i) * w 0 := by
  constructor
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have e : ∀ i ∈ Finset.range n,
          (∏ i' ∈ Finset.Ico (i + 1) (n + 1), r i') * (κ (w (i + 1)) - r i * κ (w i))
            = r n * ((∏ i' ∈ Finset.Ico (i + 1) n, r i') * (κ (w (i + 1)) - r i * κ (w i))) := by
        intro i hi
        rw [Finset.prod_Ico_succ_top (by have := Finset.mem_range.mp hi; omega)]
        ring
      rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ih]
      simp
      ring
  · induction n with
    | zero => simp
    | succ n ih => rw [hw, ih, Finset.prod_range_succ]; ring

/-- ATG.10.C06 (1), steps of both signs: from the rate `w₀ 2^a 3^b` with whole numbers `a`, `b` of
either sign the mismatch of the doubling is `6 β₃ w₀³ 8^a 27^b`, that of the tripling
`24 β₃ w₀³ 8^a 27^b`, and that of the sum of the rates `w` and `2w` is `18 β₃ w³`. -/
theorem step_labels_both_signs (β w0 : ℝ) (a b : ℤ) :
    β * (2 * (w0 * 2 ^ a * 3 ^ b)) ^ 3 - 2 * (β * (w0 * 2 ^ a * 3 ^ b) ^ 3)
        = 6 * (β * w0 ^ 3) * 8 ^ a * 27 ^ b ∧
    β * (3 * (w0 * 2 ^ a * 3 ^ b)) ^ 3 - 3 * (β * (w0 * 2 ^ a * 3 ^ b) ^ 3)
        = 24 * (β * w0 ^ 3) * 8 ^ a * 27 ^ b ∧
    ∀ w : ℝ, β * (3 * w) ^ 3 - β * w ^ 3 - β * (2 * w) ^ 3 = 18 * (β * w ^ 3) := by
  have e8 : ((2 : ℝ) ^ a) ^ 3 = 8 ^ a := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; norm_num
  have e27 : ((3 : ℝ) ^ b) ^ 3 = 27 ^ b := by
    rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; norm_num
  refine ⟨?_, ?_, fun w => by ring⟩
  · rw [← e8, ← e27]; ring
  · rw [← e8, ← e27]; ring

/-- ATG.10.C06 (2), (3): with the strength `F(q) = 1 / (max(1,|q|_p) max(1,|q|_r))` of the order of
two different primes `p`, `r` (ATG.10.C05 (2)): a step along `p`, which multiplies the label by `p³`,
multiplies the strength by `p^{min(3,v)}`, `p^v` the power of `p` in the denominator of the label, and
leaves the factor of the other prime; and `F(q) F(p³r³q) = F(p³q) F(r³q)`. -/
theorem strengths_on_lattice_of_steps (p r : ℕ) [hp : Fact p.Prime] [hr : Fact r.Prime]
    (hpr : p ≠ r) (q : ℚ) :
    (∀ v : ℕ, padicNorm p q = (p : ℚ) ^ v →
      max 1 (padicNorm p q) / max 1 (padicNorm p ((p : ℚ) ^ 3 * q)) = (p : ℚ) ^ (min 3 v)) ∧
    padicNorm r ((p : ℚ) ^ 3 * q) = padicNorm r q ∧
    (1 / (max 1 (padicNorm p q) * max 1 (padicNorm r q))) *
        (1 / (max 1 (padicNorm p ((p : ℚ) ^ 3 * (r : ℚ) ^ 3 * q))
          * max 1 (padicNorm r ((p : ℚ) ^ 3 * (r : ℚ) ^ 3 * q))))
      = (1 / (max 1 (padicNorm p ((p : ℚ) ^ 3 * q)) * max 1 (padicNorm r ((p : ℚ) ^ 3 * q)))) *
        (1 / (max 1 (padicNorm p ((r : ℚ) ^ 3 * q)) * max 1 (padicNorm r ((r : ℚ) ^ 3 * q)))) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have npp : padicNorm p (p : ℚ) = (p : ℚ)⁻¹ := padicNorm.padicNorm_p hp.out.one_lt
  have nrr : padicNorm r (r : ℚ) = (r : ℚ)⁻¹ := padicNorm.padicNorm_p hr.out.one_lt
  have npr : padicNorm p (r : ℚ) = 1 := padicNorm.padicNorm_of_prime_of_ne hpr
  have nrp : padicNorm r (p : ℚ) = 1 := padicNorm.padicNorm_of_prime_of_ne (Ne.symm hpr)
  have powp : ∀ x : ℚ, padicNorm p (x ^ 3) = padicNorm p x ^ 3 := fun x => by
    rw [pow_three, padicNorm.mul, padicNorm.mul]; ring
  have powr : ∀ x : ℚ, padicNorm r (x ^ 3) = padicNorm r x ^ 3 := fun x => by
    rw [pow_three, padicNorm.mul, padicNorm.mul]; ring
  have a1 : padicNorm p ((p : ℚ) ^ 3 * q) = ((p : ℚ)⁻¹) ^ 3 * padicNorm p q := by
    rw [padicNorm.mul, powp, npp]
  have a2 : padicNorm r ((p : ℚ) ^ 3 * q) = padicNorm r q := by
    rw [padicNorm.mul, powr, nrp]; simp
  have a3 : padicNorm p ((r : ℚ) ^ 3 * q) = padicNorm p q := by
    rw [padicNorm.mul, powp, npr]; simp
  have a4 : padicNorm r ((r : ℚ) ^ 3 * q) = ((r : ℚ)⁻¹) ^ 3 * padicNorm r q := by
    rw [padicNorm.mul, powr, nrr]
  have a5 : padicNorm p ((p : ℚ) ^ 3 * (r : ℚ) ^ 3 * q) = ((p : ℚ)⁻¹) ^ 3 * padicNorm p q := by
    rw [padicNorm.mul, padicNorm.mul, powp, powp, npp, npr]; simp
  have a6 : padicNorm r ((p : ℚ) ^ 3 * (r : ℚ) ^ 3 * q) = ((r : ℚ)⁻¹) ^ 3 * padicNorm r q := by
    rw [padicNorm.mul, padicNorm.mul, powr, powr, nrp, nrr]; simp
  refine ⟨fun v hv => ?_, a2, ?_⟩
  · rw [a1, hv]
    have h1v : (1 : ℚ) ≤ (p : ℚ) ^ v := one_le_pow₀ hp1.le
    rw [max_eq_right h1v]
    rcases le_or_gt 3 v with h3 | h3
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le h3
      have e : ((p : ℚ)⁻¹) ^ 3 * (p : ℚ) ^ (3 + u) = (p : ℚ) ^ u := by
        rw [pow_add]; field_simp
      rw [e, max_eq_right (one_le_pow₀ hp1.le), min_eq_left h3, pow_add]
      field_simp
    · have e : ((p : ℚ)⁻¹) ^ 3 * (p : ℚ) ^ v ≤ 1 := by
        rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]
        exact pow_le_pow_right₀ hp1.le h3.le
      rw [max_eq_left e, min_eq_right h3.le, div_one]
  · rw [a1, a2, a3, a4, a5, a6]; ring

/-! ## ATG.10.C03 (2), (4): the strength along the steps, and the number of steps within a bound -/

/-- ATG.10.C03 (2): with the strength `|sin z / z|` at `z_n = a b'^{3n+3}`, `|b'| < 1`: where
`|z_n| ≤ 1` the strength differs from one by at most `z_n² / 4`, which is `(a² b'⁶ / 4) |b'|^{6n}`;
so upward the strength tends to one. Downward, for every `z ≠ 0`, the strength is at most `1/|z|`,
which for `z = a b'^{3n+3}` with `b' = -1/b` is `|b|^{3n+3} / |a|`. -/
theorem strength_along_cascade :
    (∀ z : ℝ, z ≠ 0 → |z| ≤ 1 → abs (1 - |Real.sin z / z|) ≤ z ^ 2 / 4) ∧
    (∀ a b' : ℝ, a ≠ 0 → b' ≠ 0 → |b'| < 1 →
      Tendsto (fun n : ℕ => |Real.sin (a * b' ^ (3 * n + 3)) / (a * b' ^ (3 * n + 3))|) atTop
        (𝓝 1)) ∧
    (∀ z : ℝ, z ≠ 0 → |Real.sin z / z| ≤ 1 / |z|) := by
  have hbound : ∀ z : ℝ, z ≠ 0 → |z| ≤ 1 → abs (1 - |Real.sin z / z|) ≤ z ^ 2 / 4 := by
    intro z hz hz1
    have hs := Real.sin_bound hz1
    have hzpos : 0 < |z| := abs_pos.mpr hz
    have h1 : |Real.sin z / z - 1| ≤ z ^ 2 / 4 := by
      have e : Real.sin z / z - 1 = (Real.sin z - (z - z ^ 3 / 6)) / z - z ^ 2 / 6 := by
        field_simp; ring
      rw [e]
      have h2 : |(Real.sin z - (z - z ^ 3 / 6)) / z| ≤ |z| ^ 4 / 100 := by
        rw [abs_div, div_le_iff₀ hzpos]
        calc |Real.sin z - (z - z ^ 3 / 6)| ≤ |z| ^ 5 / 100 := hs
          _ = |z| ^ 4 / 100 * |z| := by ring
      have h3 : |z| ^ 4 ≤ |z| ^ 2 := pow_le_pow_of_le_one (abs_nonneg z) hz1 (by norm_num)
      have h4 : |z| ^ 2 = z ^ 2 := sq_abs z
      calc |(Real.sin z - (z - z ^ 3 / 6)) / z - z ^ 2 / 6|
          ≤ |(Real.sin z - (z - z ^ 3 / 6)) / z| + |z ^ 2 / 6| := abs_sub _ _
        _ ≤ |z| ^ 4 / 100 + z ^ 2 / 6 := by
            rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ z ^ 2 / 6)]; linarith
        _ ≤ z ^ 2 / 4 := by nlinarith [sq_nonneg z]
    have hpos : 0 ≤ Real.sin z / z := by
      have := abs_le.mp h1
      nlinarith [sq_nonneg z, sq_abs z, abs_nonneg z]
    rw [abs_of_nonneg hpos, abs_sub_comm]; exact h1
  refine ⟨hbound, fun a b' ha hb0 hb' => ?_, fun z hz => ?_⟩
  · have hz : Tendsto (fun n : ℕ => a * b' ^ (3 * n + 3)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => b' ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb'
      have h2 : Tendsto (fun n : ℕ => 3 * n + 3) atTop atTop :=
        tendsto_atTop_mono (fun n => (by omega : n ≤ 3 * n + 3)) tendsto_id
      simpa using (h1.comp h2).const_mul a
    have hz2 : Tendsto (fun n : ℕ => (a * b' ^ (3 * n + 3)) ^ 2 / 4) atTop (𝓝 0) := by
      simpa using (hz.pow 2).div_const 4
    have hev : ∀ᶠ n : ℕ in atTop, |a * b' ^ (3 * n + 3)| ≤ 1 := by
      have := hz.abs
      simp only [abs_zero] at this
      exact this.eventually (eventually_le_nhds (by norm_num))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ hz2
    filter_upwards [hev] with n hn
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact hbound _ (mul_ne_zero ha (pow_ne_zero _ hb0)) hn
  · rw [abs_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one z) (abs_nonneg z)

/-- ATG.10.C03 (4): the error of the phase over the length, `A b^{3n}` with `A = |e D₀| ℓ > 0` and
`b > 1`, stays within the bound `η > 0` exactly for the steps `n ≥ 0` below
`max (0, 1 + ⌊log (η / A) / (3 log b)⌋)`. -/
theorem steps_within_bound {A η b : ℝ} (hA : 0 < A) (hη : 0 < η) (hb : 1 < b) (n : ℕ) :
    A * b ^ (3 * n) ≤ η ↔
      (n : ℤ) < max 0 (1 + ⌊Real.log (η / A) / (3 * Real.log b)⌋) := by
  have hlb : 0 < Real.log b := Real.log_pos hb
  have hb0 : 0 < b := by linarith
  have e1 : A * b ^ (3 * n) ≤ η ↔ (n : ℝ) ≤ Real.log (η / A) / (3 * Real.log b) := by
    rw [le_div_iff₀ (by positivity), ← le_div_iff₀' hA,
      ← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow]
    push_cast
    constructor <;> intro h <;> linarith
  rw [e1]
  have e2 : (n : ℝ) ≤ Real.log (η / A) / (3 * Real.log b) ↔
      (n : ℤ) ≤ ⌊Real.log (η / A) / (3 * Real.log b)⌋ := by
    rw [Int.le_floor]; simp
  rw [e2]
  constructor
  · intro h; exact lt_max_of_lt_right (by omega)
  · intro h
    rcases lt_max_iff.mp h with h' | h'
    · have : (0 : ℤ) ≤ n := Int.natCast_nonneg n
      omega
    · omega

/-! ## ATG.10.T06 (1), ATG.10.T07 (2): the returns of a lattice modulo whole turns -/

section ReturnsCount

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A step for ATG.10.T06 and ATG.10.T07: the lattice of the integer combinations of the columns of
an integer matrix with a determinant other than zero has the index `|det|`. -/
theorem column_lattice_index (C : Matrix ι ι ℤ) (hC : C.det ≠ 0) :
    (C.mulVecLin.toAddMonoidHom).range.index = C.det.natAbs := by
  have hinj : Function.Injective C.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hC hv
  set N : Submodule ℤ (ι → ℤ) := LinearMap.range C.mulVecLin with hN
  have h := Submodule.natAbs_det_equiv N (LinearEquiv.ofInjective C.mulVecLin hinj)
  have hlin : N.subtype ∘ₗ AddMonoidHom.toIntLinearMap
      ((LinearEquiv.ofInjective C.mulVecLin hinj : (ι → ℤ) ≃ₗ[ℤ] N) : (ι → ℤ) →+ N)
        = Matrix.toLin' C := by
    ext v i
    rfl
  rw [hlin, LinearMap.det_toLin'] at h
  rw [h]
  have hsub : (C.mulVecLin.toAddMonoidHom).range = N.toAddSubgroup := by
    ext x
    simp [hN]
  rw [hsub]
  rfl

/-- ATG.10.T06, ATG.10.T07: the vectors of `ℝ^r` whose entries are whole multiples of `c`; for
`c = 1` the whole turns, for `c = 2π` the whole turns of phases counted in radians. -/
def wholeMultiples (ι : Type*) (c : ℝ) : AddSubgroup (ι → ℝ) where
  carrier := {θ | ∀ i, ∃ z : ℤ, θ i = c * z}
  zero_mem' := fun i => ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb i
    obtain ⟨x, hx⟩ := ha i
    obtain ⟨y, hy⟩ := hb i
    exact ⟨x + y, by simp [hx, hy]; ring⟩
  neg_mem' := by
    intro a ha i
    obtain ⟨x, hx⟩ := ha i
    exact ⟨-x, by simp [hx]⟩

/-- ATG.10.T06, ATG.10.T07: the displacements `θ` for which every entry of `C θ` is a whole multiple
of `c`: for `c = 1` the turns that leave unchanged every label of the lattice of the rows of `C`. -/
def returnsOfRows (C : Matrix ι ι ℤ) (c : ℝ) : AddSubgroup (ι → ℝ) :=
  (wholeMultiples ι c).comap (C.map (Int.cast : ℤ → ℝ)).mulVecLin.toAddMonoidHom

omit [DecidableEq ι] in
/-- Membership in `returnsOfRows`, written out. -/
theorem mem_returnsOfRows (C : Matrix ι ι ℤ) (c : ℝ) (θ : ι → ℝ) :
    θ ∈ returnsOfRows C c ↔ ∀ i, ∃ z : ℤ, ∑ j, (C i j : ℝ) * θ j = c * z := Iff.rfl

/-- ATG.10.T06 (1), ATG.10.T07 (2), the count: for an integer matrix `C` with a determinant other
than zero and `c ≠ 0`, the displacements `θ` with all entries of `C θ` whole multiples of `c`, taken
modulo the displacements with all entries whole multiples of `c`, are `|det C|` in number. -/
theorem returns_count (C : Matrix ι ι ℤ) (hC : C.det ≠ 0) {c : ℝ} (hc : c ≠ 0) :
    (wholeMultiples ι c).relIndex (returnsOfRows C c) = C.det.natAbs := by
  set Cr : Matrix ι ι ℝ := C.map (Int.cast : ℤ → ℝ) with hCr
  have hdet : Cr.det ≠ 0 := by
    have : Cr.det = ((C.det : ℤ) : ℝ) := by
      rw [hCr]; exact ((Int.castRingHom ℝ).map_det C).symm
    rw [this]; exact_mod_cast hC
  set F : (ι → ℝ) →+ (ι → ℝ) := Cr.mulVecLin.toAddMonoidHom with hF
  have hFinj : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet hv
  have hFsurj : Function.Surjective F := by
    intro y
    refine ⟨Cr⁻¹ *ᵥ y, ?_⟩
    change Cr *ᵥ (Cr⁻¹ *ᵥ y) = y
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  -- the integer vectors, scaled by `c`
  let Zi : (ι → ℤ) →+ (ι → ℝ) :=
    { toFun := fun v i => c * (v i : ℝ)
      map_zero' := by funext i; simp
      map_add' := fun a b => by funext i; simp; ring }
  have hZiinj : Function.Injective Zi := by
    intro a b hab
    funext i
    have := congrFun hab i
    simp only [Zi, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    exact_mod_cast mul_left_cancel₀ hc this
  have hZ : wholeMultiples ι c = (⊤ : AddSubgroup (ι → ℤ)).map Zi := by
    ext θ
    constructor
    · intro h
      choose z hz using h
      exact ⟨z, AddSubgroup.mem_top _, funext fun i => (hz i).symm⟩
    · rintro ⟨z, -, rfl⟩ i
      exact ⟨z i, rfl⟩
  have hcomm : F.comp Zi = Zi.comp C.mulVecLin.toAddMonoidHom := by
    ext v i
    simp only [AddMonoidHom.comp_apply, hF, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply,
      Zi, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Matrix.mulVec, dotProduct, hCr, Matrix.map_apply]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hmapZ : (wholeMultiples ι c).map F
      = (C.mulVecLin.toAddMonoidHom).range.map Zi := by
    rw [hZ, AddSubgroup.map_map, hcomm, ← AddSubgroup.map_map, ← AddMonoidHom.range_eq_map]
  have hA : (returnsOfRows C c).map F = wholeMultiples ι c :=
    AddSubgroup.map_comap_eq_self_of_surjective hFsurj _
  rw [← AddSubgroup.relIndex_map_map_of_injective _ _ hFinj, hA, hmapZ]
  conv_lhs => rw [hZ]
  rw [AddSubgroup.relIndex_map_map_of_injective _ _ hZiinj, AddSubgroup.relIndex_top_right,
    column_lattice_index C hC]

/-- ATG.10.T06 (1): for the lattice `Λ` of labels generated by the rows of an integer matrix `C`
with a determinant other than zero (a lattice of finite index given by a basis), the turns that leave
every label of `Λ` unchanged are the `θ` with `C θ` whole; and their classes modulo whole turns, the
class zero included, are as many as the order of `ℤ^r / Λ`, which is `|det C|`. -/
theorem windings_count (C : Matrix ι ι ℤ) (hC : C.det ≠ 0) :
    (∀ θ : ι → ℝ, (∀ m ∈ AddSubgroup.closure (Set.range C), ManyLabels.Fixes θ m) ↔
      θ ∈ returnsOfRows C 1) ∧
    (wholeMultiples ι 1).relIndex (returnsOfRows C 1)
      = (AddSubgroup.closure (Set.range C)).index ∧
    (AddSubgroup.closure (Set.range C)).index = C.det.natAbs := by
  have hidx : (AddSubgroup.closure (Set.range C)).index = C.det.natAbs := by
    have hrange : AddSubgroup.closure (Set.range C) = (Cᵀ.mulVecLin.toAddMonoidHom).range := by
      apply le_antisymm
      · rw [AddSubgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        refine ⟨Pi.single i 1, ?_⟩
        funext k
        simp
      · rintro _ ⟨v, rfl⟩
        have e : Cᵀ.mulVecLin.toAddMonoidHom v = ∑ j, v j • C j := by
          funext k
          change ∑ j, Cᵀ k j * v j = (∑ j, v j • C j) k
          rw [Finset.sum_apply]
          exact Finset.sum_congr rfl fun j _ => by simp [Matrix.transpose_apply, mul_comm]
        rw [e]
        exact sum_mem fun j _ =>
          zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self j)) _
    rw [hrange, column_lattice_index Cᵀ (by rwa [Matrix.det_transpose]), Matrix.det_transpose]
  refine ⟨fun θ => ?_, ?_, hidx⟩
  · rw [mem_returnsOfRows]
    constructor
    · intro h i
      obtain ⟨z, hz⟩ := h (C i) (AddSubgroup.subset_closure ⟨i, rfl⟩)
      exact ⟨z, by rw [one_mul]; exact hz⟩
    · intro h m hm
      have hle : AddSubgroup.closure (Set.range C) ≤ ManyLabels.fixed θ := by
        rw [AddSubgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        obtain ⟨z, hz⟩ := h i
        exact ⟨z, by rw [← one_mul (z : ℝ)]; exact hz⟩
      exact hle hm
  · rw [hidx]; exact returns_count C hC one_ne_zero

/-- ATG.10.T07 (2): for an integer matrix `C` of conversions with a determinant other than zero and
weights `γ_i > 0`, the phases at which `-∑ γ_i cos (C φ)_i` has a minimum (in a neighbourhood) are
exactly those with every `(C φ)_i` a whole turn `2π z`; they form a group, so that any two of them
differ by a displacement that leaves every `(C φ)_i` unchanged modulo a whole turn; and modulo whole
turns of the phases they are `|det C|` in number. -/
theorem stable_states_of_network (C : Matrix ι ι ℤ) (hC : C.det ≠ 0) (γ : ι → ℝ)
    (hγ : ∀ i, 0 < γ i) :
    (∀ φ : ι → ℝ,
      IsLocalMin (fun ψ : ι → ℝ => -∑ i, γ i * Real.cos (∑ j, (C i j : ℝ) * ψ j)) φ ↔
        φ ∈ returnsOfRows C (2 * Real.pi)) ∧
    (wholeMultiples ι (2 * Real.pi)).relIndex (returnsOfRows C (2 * Real.pi)) = C.det.natAbs := by
  refine ⟨fun φ => ?_, returns_count C hC (by positivity)⟩
  rw [mem_returnsOfRows]
  constructor
  · intro hmin i
    set Cr : Matrix ι ι ℝ := C.map (Int.cast : ℤ → ℝ) with hCr
    have hdet : Cr.det ≠ 0 := by
      have : Cr.det = ((C.det : ℤ) : ℝ) := by
        rw [hCr]; exact ((Int.castRingHom ℝ).map_det C).symm
      rw [this]; exact_mod_cast hC
    set v : ι → ℝ := Cr⁻¹ *ᵥ Pi.single i 1 with hv
    have hCv : ∀ k, ∑ j, (C k j : ℝ) * v j = if k = i then 1 else 0 := by
      intro k
      have h1 : Cr *ᵥ v = Pi.single i 1 := by
        rw [hv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
          Matrix.one_mulVec]
      have h2 := congrFun h1 k
      simp only [Matrix.mulVec, dotProduct, hCr, Matrix.map_apply, Pi.single_apply] at h2
      exact h2
    set a : ι → ℝ := fun k => ∑ j, (C k j : ℝ) * φ j with ha
    have hline : ∀ s : ℝ, (-∑ k, γ k * Real.cos (∑ j, (C k j : ℝ) * (φ + s • v) j))
        = (-∑ k, γ k * Real.cos (a k)) + γ i * Real.cos (a i) - γ i * Real.cos (a i + s) := by
      intro s
      have e : ∀ k, ∑ j, (C k j : ℝ) * (φ + s • v) j = a k + if k = i then s else 0 := by
        intro k
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, ha]
        congr 1
        have : ∑ j, (C k j : ℝ) * (s * v j) = s * ∑ j, (C k j : ℝ) * v j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [this, hCv]; split_ifs <;> simp
      simp only [e]
      have e2 : ∑ k, γ k * Real.cos (a k + if k = i then s else 0)
          = ∑ k, γ k * Real.cos (a k) - γ i * Real.cos (a i) + γ i * Real.cos (a i + s) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (f := fun k => γ k * Real.cos (a k)) _ (Finset.mem_univ i)]
        have : ∑ k ∈ Finset.univ.erase i, γ k * Real.cos (a k + if k = i then s else 0)
            = ∑ k ∈ Finset.univ.erase i, γ k * Real.cos (a k) :=
          Finset.sum_congr rfl fun k hk => by
            simp only [Finset.ne_of_mem_erase hk, ↓reduceIte, add_zero]
        rw [this]; simp only [↓reduceIte]; ring
      rw [e2]; ring
    have hcont : ContinuousAt (fun s : ℝ => φ + s • v) 0 := by fun_prop
    have h0 : (fun s : ℝ => φ + s • v) 0 = φ := by simp
    have hmin' : ∀ᶠ s in 𝓝 (0 : ℝ), Real.cos (a i + s) ≤ Real.cos (a i) := by
      have hev : ∀ᶠ ψ in 𝓝 ((fun s : ℝ => φ + s • v) 0),
          (-∑ k, γ k * Real.cos (∑ j, (C k j : ℝ) * φ j))
            ≤ -∑ k, γ k * Real.cos (∑ j, (C k j : ℝ) * ψ j) := by
        rw [h0]; exact hmin
      have := hcont.eventually hev
      filter_upwards [this] with s hs
      rw [hline s] at hs
      have hg := hγ i
      have : γ i * Real.cos (a i + s) ≤ γ i * Real.cos (a i) := by linarith
      exact le_of_mul_le_mul_left this hg
    -- the sine vanishes
    have hsin : Real.sin (a i) = 0 := by
      have hmax : IsLocalMax (fun s : ℝ => Real.cos (a i + s)) 0 := by
        filter_upwards [hmin'] with s hs
        simpa using hs
      have hder : HasDerivAt (fun s : ℝ => Real.cos (a i + s)) (-Real.sin (a i + 0) * 1) 0 :=
        ((hasDerivAt_id' (0 : ℝ)).const_add (a i)).cos
      have := hmax.hasDerivAt_eq_zero hder
      simpa using this
    have hcos : Real.cos (a i) = 1 := by
      have hsq := Real.sin_sq_add_cos_sq (a i)
      rw [hsin] at hsq
      have h1 : Real.cos (a i) = 1 ∨ Real.cos (a i) = -1 := by
        exact mul_self_eq_one_iff.mp (by nlinarith)
      rcases h1 with h1 | h1
      · exact h1
      · exfalso
        have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), Real.cos s = 1 ∧ s ≠ 0 ∧ s ∈ Set.Ioo (-(2 * Real.pi)) (2 * Real.pi) := by
          have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), Real.cos (a i + s) ≤ Real.cos (a i) :=
            hmin'.filter_mono nhdsWithin_le_nhds
          have h3 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ∈ Set.Ioo (-(2 * Real.pi)) (2 * Real.pi) :=
            nhdsWithin_le_nhds (Ioo_mem_nhds (a := -(2 * Real.pi)) (b := 2 * Real.pi)
              (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
          filter_upwards [h2, h3, self_mem_nhdsWithin] with s hs hI hne
          refine ⟨?_, hne, hI⟩
          rw [Real.cos_add, hsin, h1] at hs
          have := Real.cos_le_one s
          linarith
        obtain ⟨s, hs1, hs0, hsI⟩ := hev.exists
        exact hs0 ((Real.cos_eq_one_iff_of_lt_of_lt hsI.1 hsI.2).mp hs1)
    obtain ⟨z, hz⟩ := (Real.cos_eq_one_iff (a i)).mp hcos
    exact ⟨z, (hz.symm.trans (by ring) : a i = 2 * Real.pi * z)⟩
  · intro h
    refine Filter.Eventually.of_forall fun ψ => ?_
    have hφ : ∀ i, Real.cos (∑ j, (C i j : ℝ) * φ j) = 1 := by
      intro i
      obtain ⟨z, hz⟩ := h i
      rw [hz, mul_comm]
      exact (Real.cos_eq_one_iff _).mpr ⟨z, rfl⟩
    simp only [hφ, mul_one, neg_le_neg_iff]
    exact Finset.sum_le_sum fun i _ => by
      have := Real.cos_le_one (∑ j, (C i j : ℝ) * ψ j)
      nlinarith [hγ i]

/-- ATG.10.T07 (2), for the network of `m + 1` lines: the stable states of the phases are the phases
with every `(C φ)_i` a whole turn, and modulo whole turns they are `2 (m + 1) + 1` in number. -/
theorem network_stable_states (m : ℕ) (γ : Fin (m + 1) → ℝ) (hγ : ∀ i, 0 < γ i) :
    (∀ φ : Fin (m + 1) → ℝ,
      IsLocalMin (fun ψ : Fin (m + 1) → ℝ =>
          -∑ i, γ i * Real.cos (∑ j, (networkMatrix m i j : ℝ) * ψ j)) φ ↔
        φ ∈ returnsOfRows (networkMatrix m) (2 * Real.pi)) ∧
    (wholeMultiples (Fin (m + 1)) (2 * Real.pi)).relIndex
        (returnsOfRows (networkMatrix m) (2 * Real.pi)) = 2 * m + 3 := by
  have hdet : (networkMatrix m).det ≠ 0 := by
    intro h
    have := (network_det_every_m m).2
    rw [h] at this
    simp at this
  have h := stable_states_of_network (networkMatrix m) hdet γ hγ
  exact ⟨h.1, by rw [h.2, (network_det_every_m m).2]⟩

end ReturnsCount

/-! ## ATG.12.T01: maps between formats, and faithfulness with all local maps -/

/-- ATG.12.T01, for a map between two formats: a linear map `U : V → W` has a map `Ū` between the
quotients by the subspaces `N`, `N'` that the readings do not see, with `q' U = Ū q`, exactly when
`U(N) ⊆ N'`, and `Ū` is then unique. -/
theorem descends_iff_between_formats {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (N : Submodule R V) (N' : Submodule R W) (U : V →ₗ[R] W) :
    (∃! Ubar : V ⧸ N →ₗ[R] W ⧸ N', Ubar ∘ₗ N.mkQ = N'.mkQ ∘ₗ U) ↔ N ≤ N'.comap U := by
  constructor
  · rintro ⟨Ubar, hU, -⟩ n hn
    rw [Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero N']
    have h1 := LinearMap.congr_fun hU n
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply] at h1
    rw [← h1, (Submodule.Quotient.mk_eq_zero N).mpr hn, map_zero]
  · intro h
    refine ⟨N.mapQ N' U h, LinearMap.ext fun v => rfl, fun Ubar hU => ?_⟩
    apply Submodule.linearMap_qext
    rw [hU]
    exact LinearMap.ext fun v => rfl

section LocalMaps

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : σ → Type*} [∀ x, Fintype (ι x)]
  [∀ x, DecidableEq (ι x)] {K : Type*} [Field K]

/-- ATG.12.T01, the last part: if all local linear maps are available, a non-zero subspace of the
tensors of a fixed format that all of them keep is the whole space; so a subspace kept by all local
maps that is not the whole space, the kernel of a non-zero quotient compatible with every local map,
is zero, and the quotient is faithful. Tensors are given by their coefficients, and the local maps by
their matrices at the sites (`restrict`). -/
theorem invariant_under_local_maps (N : Submodule K ((∀ x, ι x) → K))
    (hN : ∀ (f : ∀ x, ι x → ι x → K), ∀ T ∈ N, restrict f T ∈ N) :
    (N ≠ ⊥ → N = ⊤) ∧ (N ≠ ⊤ → N = ⊥) := by
  have key : N ≠ ⊥ → N = ⊤ := by
    intro hne
    obtain ⟨T, hT, hT0⟩ := (Submodule.ne_bot_iff N).mp hne
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, T i₀ ≠ 0 := by
      by_contra h
      exact hT0 (funext fun i => not_not.mp fun hne => h ⟨i, hne⟩)
    have hsingle : ∀ j : ∀ x, ι x, (Pi.single j 1 : (∀ x, ι x) → K) ∈ N := by
      intro j
      have hmem := hN (fun x a b => if a = j x ∧ b = i₀ x then 1 else 0) T hT
      have e : restrict (fun x a b => if a = j x ∧ b = i₀ x then (1 : K) else 0) T
          = T i₀ • (Pi.single j 1 : (∀ x, ι x) → K) := by
        funext i'
        simp only [restrict, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        have hprod : ∀ i : ∀ x, ι x,
            (∏ x, if i' x = j x ∧ i x = i₀ x then (1 : K) else 0)
              = if i' = j ∧ i = i₀ then 1 else 0 := by
          intro i
          rw [Finset.prod_ite_zero]
          simp only [Finset.prod_const_one, Finset.mem_univ, forall_true_left]
          refine if_congr ?_ rfl rfl
          constructor
          · intro h; exact ⟨funext fun x => (h x).1, funext fun x => (h x).2⟩
          · rintro ⟨rfl, rfl⟩ x; exact ⟨rfl, rfl⟩
        simp only [hprod]
        by_cases hij : i' = j
        · subst hij
          simp
        · simp [hij]
      rw [e] at hmem
      have := N.smul_mem (T i₀)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hi₀, one_smul] at this
    rw [eq_top_iff]
    intro g _
    have hg : g = ∑ j, g j • (Pi.single j 1 : (∀ x, ι x) → K) := by
      funext i
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hg]
    exact N.sum_mem fun j _ => N.smul_mem _ (hsingle j)
  exact ⟨key, fun h => by_contra fun hne => h (key hne)⟩

end LocalMaps

/-! ## ATG.03.C08: the planar inequality, and the example of two diagonal tensors -/

/-- ATG.03.C08, the planar inequality: if the planar values add on the products, so that
`H(U) + n H(A) = H(V) + n H(B)`, and those of the hidden parts lie in `[0, c]`, then
`n |H(A) - H(B)| ≤ c`. -/
theorem hidden_part_planar_bound {HU HV HA HB n c : ℝ} (hn : 0 ≤ n)
    (h : HU + n * HA = HV + n * HB) (hU : 0 ≤ HU ∧ HU ≤ c) (hV : 0 ≤ HV ∧ HV ≤ c) :
    n * |HA - HB| ≤ c := by
  rw [← abs_of_nonneg hn, ← abs_mul, abs_le]
  constructor <;> nlinarith [hU.1, hU.2, hV.1, hV.2]

/-- ATG.03.C08, the example of the diagonal tensors `A = D(1, 2, 32)` and `B = D(1, 8, 8)` at the
prime two, with `x = 2^{-λ/w}`: the exponents `0, 1, 5` and `0, 3, 3` have the same sum, so that the
slopes at small scale agree; the sums `1 + x + x⁵` and `1 + 2x³` differ by `x (1 - x²)² > 0` at every
scale; at `λ = w` they are `49/32` and `40/32`; and the difference of the losses
`w log (3 / sum)` is then `-w log (49/40)`. -/
theorem two_diagonal_tensors_example :
    (0 + 1 + 5 = 0 + 3 + 3) ∧
    (∀ x : ℝ, (1 + x + x ^ 5) - (1 + 2 * x ^ 3) = x * (1 - x ^ 2) ^ 2) ∧
    (∀ x : ℝ, 0 < x → x < 1 → 0 < x * (1 - x ^ 2) ^ 2) ∧
    ((1 : ℝ) + 1 / 2 + (1 / 2) ^ 5 = 49 / 32 ∧ (1 : ℝ) + 2 * (1 / 2) ^ 3 = 40 / 32) ∧
    ∀ w : ℝ, w * Real.log (3 / (49 / 32)) - w * Real.log (3 / (40 / 32))
      = -(w * Real.log (49 / 40)) := by
  refine ⟨rfl, fun x => by ring, fun x h0 h1 => ?_, ⟨by norm_num, by norm_num⟩, fun w => ?_⟩
  · have : 0 < 1 - x ^ 2 := by nlinarith
    positivity
  · rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num)]
    ring

/-! ## ATG.09.T04: the sums over the modes, the factor of the length, the steps of two primes -/

/-- ATG.09.T04 (3), the sums over the modes: with `x = π r / L` the laws of a closed scale direction
for two carriers at the same scale, `coth x / r` for the even and `1 / (r sinh x)` for the odd kind,
are sums of laws `e^{-μ r} / r`, `μ ≥ 0`, with positive coefficients: `1/r` and twice the laws with
`μ = 2 (n + 1) π / L`, and twice the laws with `μ = (2n + 1) π / L`. -/
theorem closed_scale_laws_as_sums {r L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    HasSum (fun n : ℕ => 2 * (Real.exp (-(2 * (n + 1) * Real.pi / L * r)) / r))
      (Real.cosh (Real.pi * r / L) / Real.sinh (Real.pi * r / L) / r - 1 / r) ∧
    HasSum (fun n : ℕ => 2 * (Real.exp (-((2 * n + 1) * Real.pi / L * r)) / r))
      (1 / Real.sinh (Real.pi * r / L) / r) := by
  have hx : 0 < Real.pi * r / L := by positivity
  constructor
  · have h := (ChargeAcrossScales.even_labels_sum hx).div_const r
    have e : (fun n : ℕ => 2 * Real.exp (-(2 * (Real.pi * r / L))) ^ (n + 1) / r)
        = fun n : ℕ => 2 * (Real.exp (-(2 * (n + 1) * Real.pi / L * r)) / r) := by
      funext n
      rw [← Real.exp_natCast_mul]
      push_cast
      rw [mul_div_assoc]
      congr 3
      ring
    rw [e] at h
    convert h using 1
    ring
  · have h := (ChargeAcrossScales.odd_labels_sum hx).div_const r
    have e : (fun n : ℕ => 2 * Real.exp (-(Real.pi * r / L)) * Real.exp (-(2 * (Real.pi * r / L))) ^ n / r)
        = fun n : ℕ => 2 * (Real.exp (-((2 * n + 1) * Real.pi / L * r)) / r) := by
      funext n
      rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add, mul_div_assoc]
      congr 3
      ring
    rw [e] at h
    exact h

/-- ATG.09.T04 (4), the factor of the length: at one and the same weight `ε₄` of the links, where the
weight of the place is `ε = L ε₄`, the law of the even kind on the length `2L` is half the sum of the
laws of the even and of the odd kind on the length `L`. -/
theorem double_length_law {r L ε₄ n₁ n₂ : ℝ} (hr : 0 < r) (hL : 0 < L) (hε : ε₄ ≠ 0) :
    n₁ * n₂ / (4 * Real.pi * (2 * L * ε₄) * r)
        * (Real.cosh (Real.pi * r / (2 * L)) / Real.sinh (Real.pi * r / (2 * L)))
      = 1 / 2 * (n₁ * n₂ / (4 * Real.pi * (L * ε₄) * r)
          * (Real.cosh (Real.pi * r / L) / Real.sinh (Real.pi * r / L))
        + n₁ * n₂ / (4 * Real.pi * (L * ε₄) * r) * (1 / Real.sinh (Real.pi * r / L))) := by
  have hx : 0 < Real.pi * r / L := by positivity
  have h := ScaleKernels.double_cover hx
  have e : Real.pi * r / L / 2 = Real.pi * r / (2 * L) := by field_simp
  rw [e] at h
  rw [h]
  have hpi := Real.pi_pos
  field_simp

/-- ATG.09.T04, remark: the ratio of the steps `log p` and `log q` of two different primes is
irrational; so a continuous reading of the open scale that returns under both steps is constant
(`two_returns_constant`). -/
theorem log_ratio_of_primes_irrational {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Irrational (Real.log p / Real.log q) := by
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  rintro ⟨x, hx⟩
  have hxpos : 0 < (x : ℝ) := by rw [hx]; positivity
  have hxpos' : 0 < x := by exact_mod_cast hxpos
  have hnum : 0 < x.num := Rat.num_pos.mpr hxpos'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnum.le
  have hden : (x.den : ℝ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hxe : (x : ℝ) = (k : ℝ) / x.den := by
    have := Rat.num_div_den x
    rw [hk] at this
    have h2 : ((x : ℚ) : ℝ) = (((k : ℤ) : ℚ) / (x.den : ℚ) : ℚ) := by rw [this]
    rw [h2]; push_cast; rfl
  have heq : (x.den : ℝ) * Real.log p = k * Real.log q := by
    have : Real.log p = (x : ℝ) * Real.log q := by rw [hx]; field_simp
    rw [this, hxe]; field_simp
  have := (ThreeScales.log_steps_independent hp hq hpq heq).1
  exact x.den_ne_zero this

/-! ## ATG.06.C04: the second bound -/

/-- ATG.06.C04, the second bound: from the relation of a film for the label two, `k_B T_c = (π/8) J`,
the bound `J ≤ κ/2` of the stiffness on the lattice and `κ ≤ 16 t / π²`, the temperature is at most
`(π/8)(8t/π²) = t/π`, which is less than `0.32 t`. The two bounds of `J` and of `κ` are hypotheses. -/
theorem strong_attraction_second_bound {T J κ t : ℝ} (ht : 0 ≤ t) (hT : T = Real.pi / 8 * J)
    (hJ : J ≤ κ / 2) (hκ : κ ≤ 16 * t / Real.pi ^ 2) :
    T ≤ Real.pi / 8 * (8 * t / Real.pi ^ 2) ∧ Real.pi / 8 * (8 * t / Real.pi ^ 2) = t / Real.pi ∧
      t / Real.pi ≤ 0.32 * t := by
  have hpi := Real.pi_pos
  refine ⟨?_, by field_simp, ?_⟩
  · rw [hT]
    have : J ≤ 8 * t / Real.pi ^ 2 := by
      calc J ≤ κ / 2 := hJ
        _ ≤ 16 * t / Real.pi ^ 2 / 2 := by linarith
        _ = 8 * t / Real.pi ^ 2 := by ring
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · rw [div_le_iff₀ hpi]
    have := Real.pi_gt_d2
    nlinarith

/-! ## ATG.14.C02: expectations, and all finite places -/

/-- ATG.14.C02, the expectation of the first part of (A): if the local value is at most
`H + log F` for every outcome of a probability law, so is its expected value. -/
theorem expected_local_bound {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (P : Ω → ℝ) (hP : MeasureTheory.Integrable P μ)
    (H logF : ℝ) (h : ∀ ω, P ω ≤ H + logF) : ∫ ω, P ω ∂μ ≤ H + logF := by
  have := MeasureTheory.integral_mono hP (MeasureTheory.integrable_const (H + logF)) h
  simpa using this

/-- ATG.14.C02, with all finite places: let the finite places be any set, the places at infinity
finitely many, the weights not negative, `P_v ≤ H` at the finite places (where the tensor is
integral) and `P_v ≤ H + log F_v` at infinity, and let the sum over all places in the second part of
(A) exist and be not negative. Then the sum of the finite losses over all finite places is not
negative, at most the sum at infinity, and this at most the height at infinity. -/
theorem finite_loss_bound_all_places {ιf ιi : Type*} [Fintype ιi] (nf : ιf → ℝ) (ni : ιi → ℝ)
    (hnf : ∀ v, 0 ≤ nf v) (hni : ∀ v, 0 ≤ ni v) (H : ℝ) (Pf : ιf → ℝ) (Pi' : ιi → ℝ)
    (logF : ιi → ℝ) (hfin : ∀ v, Pf v ≤ H) (hinf : ∀ v, Pi' v ≤ H + logF v)
    (hsum : Summable fun v => nf v * (Pf v - H))
    (hglobal : 0 ≤ ∑' v, nf v * (Pf v - H) + ∑ v, ni v * (Pi' v - H)) :
    0 ≤ ∑' v, nf v * (H - Pf v) ∧ ∑' v, nf v * (H - Pf v) ≤ ∑ v, ni v * (Pi' v - H) ∧
      ∑ v, ni v * (Pi' v - H) ≤ ∑ v, ni v * logF v := by
  have e : (fun v => nf v * (H - Pf v)) = fun v => -(nf v * (Pf v - H)) := by
    funext v; ring
  have ht : ∑' v, nf v * (H - Pf v) = -∑' v, nf v * (Pf v - H) := by
    rw [e]; exact hsum.hasSum.neg.tsum_eq
  refine ⟨?_, ?_, ?_⟩
  · exact tsum_nonneg fun v => mul_nonneg (hnf v) (by linarith [hfin v])
  · rw [ht]; linarith
  · exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (by linarith [hinf v]) (hni v)

/-! ## ATG.03.C04: a steady circulation -/

/-- ATG.03.C04, the example of a steady circulation: a constant flow `J` along `1 → 2 → 3 → 1`, with
no other flow and no external power, leaves every store stationary, while each edge of the circuit
carries `J τ` in a time `τ`. -/
theorem steady_circulation (J τ : ℝ) :
    (∀ i : Fin 3, ∑ j : Fin 3,
      ((if i = j + 1 then J else 0) - (if j = i + 1 then J else 0)) = 0) ∧
    ∫ _s in (0 : ℝ)..τ, J = J * τ := by
  constructor
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_three]
  · simp
    ring

/-! ## ATG.17.X02: equal coefficients of Schmidt -/

/-- ATG.17.X02: the matrix `5 Q`, with the rows `(3, -4)` and `(4, 3)`, has `(5Q)ᵀ (5Q) = 25 I₂`, so
that `Q` is orthogonal: the singular values of `Q` are those of `I₂`, and the states of `I₂` and of
`5 Q` have the same coefficients of Schmidt. -/
theorem example_same_schmidt :
    (!![3, -4; 4, 3] : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * !![3, -4; 4, 3] = 25 • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
    ((1 / 5 : ℚ) • (!![3, -4; 4, 3] : Matrix (Fin 2) (Fin 2) ℚ))ᵀ * ((1 / 5 : ℚ) • !![3, -4; 4, 3])
      = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-! ## ATG.03.C05 (1): the accounting of a cycle -/

/-- ATG.03.C05 (1): with heat counted positive inwards, reservoirs at the temperatures `T_j > 0`
that give the heats `Q_j`, and the entropy `Σ ≥ 0` produced, `ΔS = ∑ Q_j / T_j + Σ`; for a working
substance that returns, `ΔS = 0`, the entropy exported to the reservoirs, `-∑ Q_j / T_j`, equals `Σ`,
and is therefore not negative. -/
theorem exported_entropy_of_cycle {ι : Type*} [Fintype ι] (Q T : ι → ℝ) (ΔS σ : ℝ)
    (hbal : ΔS = ∑ j, Q j / T j + σ) (hσ : 0 ≤ σ) (hret : ΔS = 0) :
    -∑ j, Q j / T j = σ ∧ 0 ≤ -∑ j, Q j / T j := by
  have : -∑ j, Q j / T j = σ := by linarith
  exact ⟨this, by rw [this]; exact hσ⟩

end ArithmeticTensor.CoverageCompletion
