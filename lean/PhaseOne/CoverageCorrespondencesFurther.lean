import Mathlib
import PhaseOne.CoverageCorrespondences
import AbstractPhysics.ClassicalPhysics.StatisticalMechanics.FiniteReservoir
import AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations
import AbstractPhysics.Unification.FurtherStatements.BoundsAndIntegrals
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations

/-!
# Further steps of the correspondences between descriptions, continued

Steps of the derivations of the paper on the unified theory, stated with their hypotheses and proved.
The declarations, by statement:

* IV.04.T02: `no_constant_ratio_fits`.
* IV.04.D01: `statState_eq_gibbs_iff`.
* IV.04.T01 (3), (4), and the necessity in IV.04.T03: `dephase_eq_statState_iff`,
  `hermitian_zero_of_state_means`, `matrix_zero_of_state_means`, `agree_iff_scalar_compressions`,
  `sector_unit_vector`, `dephase_eq_statState_all_iff`.
* IV.04.T04: `every_start_returns`, `cycle_mean_all_places_iff`.
* IV.03.T04: `lowering_eigenvector_number_weights`, `lowering_eigenvector_poisson_weights`.
* IV.03.X02 and the remark of IV.09.T02 on an ensemble: `ensemble_amplitude_identity`.
* IV.03.T05: `occupation_laws_second_order`, `entropy_first_law`, `entropy_middle_law`,
  `entropy_third_law`.
* IV.05.T01, IV.05.T02 and the text after it: `counted_force_any_states`,
  `mean_energy_rate_any_states`, `slow_body_partition`, `homogeneous_energy_partition`,
  `homogeneous_energy_mean`.
* IV.05.X01: `equipartition_temperature`. IV.05.X02: `inv_sqrt_between`, `equal_parts_four_values`.
* IV.06.P01 (2): `body_constant_in_background`.
* IV.01.D01: `radial_relation_gradient`. IV.01.C01: `sqrt_branch_mass`.
* IV.01.X01: `quadratic_branch_any_dimension`.
* IV.01.T02: `sqrt_branch_rate_tends_to_bound`, `sqrt_branch_rate_norm_tends_to_bound`.
* IV.01.T03: `shift_is_phase_of_group`, `shift_moves_every_level`.
* IV.07.T01 (3): `transported_product_differs_positive`.
* IV.07.C01: `gaussian_aggregation`, `gaussian_aggregation_parameter`.
* IV.07.C03: `chainBondSum`, `chain_bond_sum`, `chain_no_continuation_negative`.
* IV.07.C04: `truncated_flow_inverse_square`.
* IV.07.T03: `induced_scale_action`.
* IV.08.C01, for linear maps in any dimension: `projections_of_composition_linear`,
  `sum_projections_of_unit_linear`, `occupied_weights_determined_linear`,
  `projection_from_generator_linear`.
* IV.08.X02: `sqrt_modulus_multiplicative_not_integral`.
* IV.08.T04: `no_exponent_extends_continuously`.
* The paragraph after IV.08.T05: `exact_sample_evolution_composes`, `wave_equation_keeps_first_band`.
* IV.08.X03: `small_step_first_coordinate`, `arbitrarily_small_steps`,
  `dense_reading_exceeds_every_bound`.
* IV.08.T06: `projection_trace_eq_rank`, `step_norm_identity`.
* IV.08.T07: `two_levels_return_zero`, `band_return_amplitude_close`,
  `band_return_amplitude_tends_to_zero`, `bounded_levels_infinite_in_window`.
* IV.09.T02: `number_state_exists`, `no_amplitude_map_keeps_energy`.
* IV.09.T03 (1): `mixtures_joint_occupation_differ`.
* IV.09.T03 (2): `exists_common_eigenvector`, `no_finite_span_kept_by_free_evolution`.
* IV.09.T03 (6): `state_square_reading`.
* IV.09.T03 (7) and IV.03.X01, in any dimension: `eigenvalue_weights_identity_hilbert`,
  `eigenvalue_weights_zero_iff_hilbert`.
-/

namespace PhaseOne.CoverageCorrespondencesFurther

open MeasureTheory Filter Topology

/-! ## Counted weights of a system with a finite reservoir (IV.04.T02) -/

/-- IV.04.T02, the step "so, for `n ≥ 2`, no constant ratio fits a finite reservoir": for the counted
weights `w_k = (M choose (n - k))` with `2 ≤ n < M`, no number `q` has `w_{k+1} = q w_k` for all `k < n`. -/
theorem no_constant_ratio_fits (M n : ℕ) (hn : 2 ≤ n) (hM : n < M) :
    ¬ ∃ q : ℝ, ∀ k : ℕ, k < n → (M.choose (n - (k + 1)) : ℝ) = q * M.choose (n - k) := by
  rintro ⟨q, hq⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h0 := hq 0 (by omega)
  have h1 := hq 1 (by omega)
  have e0 : m + 2 - (0 + 1) = m + 1 := by omega
  have e1 : m + 2 - (1 + 1) = m := by omega
  have e2 : m + 2 - 1 = m + 1 := by omega
  rw [e0, Nat.sub_zero] at h0
  rw [e1, e2] at h1
  have p1 : (0 : ℝ) < M.choose (m + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have p2 : (0 : ℝ) < M.choose (m + 2) := by exact_mod_cast Nat.choose_pos (by omega)
  have r1 := AbstractPhysics.ClassicalPhysics.StatisticalMechanics.reservoir_ratio M m (by omega)
  have r2 := AbstractPhysics.ClassicalPhysics.StatisticalMechanics.reservoir_ratio M (m + 1) (by omega)
  have q1 : q = ((m : ℝ) + 1) / ((M : ℝ) - m) := by
    rw [← r1, h1]; field_simp
  have q2 : q = (((m + 1 : ℕ) : ℝ) + 1) / ((M : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
    rw [← r2, h0]; field_simp
  have hMm : (m : ℝ) + 2 < M := by exact_mod_cast hM
  rw [q1] at q2
  push_cast at q2
  have d1 : (M : ℝ) - m ≠ 0 := by linarith
  have d2 : (M : ℝ) - (m + 1) ≠ 0 := by linarith
  field_simp at q2
  nlinarith

/-! ## The three occupation laws: second order and the entropies (IV.03.T05) -/

/-- IV.03.T05, the step "the three laws agree to first order in `e^{-x}` and differ at second order": for
`x > 0` the differences are `n_B - n_c = e^{-2x} / (1 - e^{-x})` and `n_c - n_F = e^{-2x} / (1 + e^{-x})`,
so that `e^{-2x} / 2 ≤ n_c - n_F ≤ e^{-2x} ≤ n_B - n_c`. -/
theorem occupation_laws_second_order (x : ℝ) (hx : 0 < x) :
    1 / (Real.exp x - 1) - Real.exp (-x) = Real.exp (-x) ^ 2 / (1 - Real.exp (-x))
      ∧ Real.exp (-x) - 1 / (Real.exp x + 1) = Real.exp (-x) ^ 2 / (1 + Real.exp (-x))
      ∧ Real.exp (-x) ^ 2 / 2 ≤ Real.exp (-x) - 1 / (Real.exp x + 1)
      ∧ Real.exp (-x) - 1 / (Real.exp x + 1) ≤ Real.exp (-x) ^ 2
      ∧ Real.exp (-x) ^ 2 ≤ 1 / (Real.exp x - 1) - Real.exp (-x) := by
  set y := Real.exp (-x) with hy
  have y0 : 0 < y := Real.exp_pos _
  have y1 : y < 1 := by
    have := Real.exp_lt_exp.2 (show -x < 0 by linarith)
    simpa [hy] using this
  have ex : Real.exp x = 1 / y := by rw [hy, Real.exp_neg]; simp
  have p1 : 0 < 1 - y := by linarith
  have eB : 1 / (Real.exp x - 1) - y = y ^ 2 / (1 - y) := by
    rw [ex]; field_simp; ring
  have eF : y - 1 / (Real.exp x + 1) = y ^ 2 / (1 + y) := by
    rw [ex]; field_simp; ring
  refine ⟨eB, eF, ?_, ?_, ?_⟩
  · rw [eF, div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith [sq_nonneg y]
  · rw [eF, div_le_iff₀ (by linarith)]; nlinarith [sq_nonneg y]
  · rw [eB, le_div_iff₀ p1]; nlinarith [sq_nonneg y]

/-- IV.03.T05, "the three expressions are the entropies of the distributions", the first law: the
occupations `0` and `1` with the weights `1 - n` and `n` have mean `n` and entropy
`-n ln n - (1 - n) ln (1 - n)`. -/
theorem entropy_first_law (n : ℝ) :
    0 * (1 - n) + 1 * n = n
      ∧ Real.negMulLog (1 - n) + Real.negMulLog n = -n * Real.log n - (1 - n) * Real.log (1 - n) := by
  refine ⟨by ring, ?_⟩
  simp only [Real.negMulLog]; ring

/-- IV.03.T05, "the three expressions are the entropies of the distributions", the middle law: the
weights `p_m = e^{-n} n^m / m!` of the number `m`, of mean `n > 0`, have
`-∑ p_m ln (p_m m!) = n - n ln n`. -/
theorem entropy_middle_law (n : ℝ) (hn : 0 < n) :
    HasSum (fun m : ℕ => -(Real.exp (-n) * (n ^ m / m.factorial)
        * Real.log (Real.exp (-n) * (n ^ m / m.factorial) * m.factorial))) (n - n * Real.log n) := by
  obtain ⟨h0, h1, -⟩ :=
    AbstractPhysics.Unification.QuantumClassicalCorrespondence.poisson_normalized_mean_variance n
  have h := (h0.mul_left n).sub (h1.mul_left (Real.log n))
  rw [mul_one, mul_comm (Real.log n) n] at h
  refine h.congr_fun fun m => ?_
  have fpos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have e : Real.exp (-n) * (n ^ m / m.factorial) * m.factorial = Real.exp (-n) * n ^ m := by
    field_simp
  rw [e, Real.log_mul (Real.exp_pos _).ne' (pow_pos hn m).ne', Real.log_exp, Real.log_pow]
  ring

/-- IV.03.T05, "the three expressions are the entropies of the distributions", the third law: the
weights `p_m = (1 - q) q^m` with `q = n / (1 + n)`, `n > 0`, sum to one, have mean `n`, and
`-∑ p_m ln p_m = (1 + n) ln (1 + n) - n ln n`. -/
theorem entropy_third_law (n : ℝ) (hn : 0 < n) :
    HasSum (fun m : ℕ => (1 - n / (1 + n)) * (n / (1 + n)) ^ m) 1
      ∧ HasSum (fun m : ℕ => (m : ℝ) * ((1 - n / (1 + n)) * (n / (1 + n)) ^ m)) n
      ∧ HasSum (fun m : ℕ => Real.negMulLog ((1 - n / (1 + n)) * (n / (1 + n)) ^ m))
          ((1 + n) * Real.log (1 + n) - n * Real.log n) := by
  have q0 : 0 < n / (1 + n) := by positivity
  have q1 : n / (1 + n) < 1 := by rw [div_lt_one (by linarith)]; linarith
  set q := n / (1 + n) with hq
  have hx : 0 < -Real.log q := by
    have := Real.log_neg q0 q1; linarith
  obtain ⟨s0, s1, -⟩ := PhaseOne.CoverageCorrespondences.occupation_variance_third_law (-Real.log q) hx
  have eq : Real.exp (-(-Real.log q)) = q := by rw [neg_neg, Real.exp_log q0]
  have en : 1 / (Real.exp (-Real.log q) - 1) = n := by
    rw [Real.exp_neg, Real.exp_log q0, hq]; field_simp; ring
  rw [eq] at s0 s1
  rw [en] at s1
  refine ⟨s0, s1, ?_⟩
  have h := (s0.mul_left (-Real.log (1 - q))).sub (s1.mul_left (Real.log q))
  have e1 : 1 - q = 1 / (1 + n) := by rw [hq]; field_simp; ring
  have ev : -Real.log (1 - q) * 1 - Real.log q * n = (1 + n) * Real.log (1 + n) - n * Real.log n := by
    rw [e1, hq, Real.log_div hn.ne' (by linarith), one_div, Real.log_inv]; ring
  rw [ev] at h
  refine h.congr_fun fun m => ?_
  have p1 : 0 < 1 - q := by linarith
  rw [Real.negMulLog, Real.log_mul p1.ne' (pow_pos q0 m).ne', Real.log_pow]
  ring

/-! ## The screen route (IV.05.X01) -/

/-- IV.05.X01, the step "`T` from equipartition over the screen": equipartition of the energy `M c²` over
a count `n` of degrees of freedom, `M c² = ½ n k_B T`, gives the temperature `T = 2 M c² / (n k_B)`. -/
theorem equipartition_temperature (M c kB count T : ℝ) (hcount : count ≠ 0) (hk : kB ≠ 0) :
    M * c ^ 2 = 1 / 2 * count * kB * T ↔ T = 2 * M * c ^ 2 / (count * kB) := by
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp

/-! ## The square-root branch and the exact condition (IV.01.C01, IV.01.T02) -/

section SqrtBranch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
/-- IV.01.C01, the step "hence `m = a Ω / c²`, `E^rest = m c²`, and with a reference `C` of energy
`E^rest = C + m c²`": with `ω''(0) = c² / Ω` the inertia `a / ω''(0)` is `a Ω / c²`, and the energy at rest
`a ω(0)` of the branch `ω = √(c² |k|² + Ω²)` is that mass times `c²`. -/
theorem sqrt_branch_mass (a c Ω C : ℝ) (hc : 0 < c) (hΩ : 0 < Ω) :
    a / (c ^ 2 / Ω) = a * Ω / c ^ 2
      ∧ a * Real.sqrt (c ^ 2 * ‖(0 : E)‖ ^ 2 + Ω ^ 2) = a / (c ^ 2 / Ω) * c ^ 2
      ∧ C + a * Real.sqrt (c ^ 2 * ‖(0 : E)‖ ^ 2 + Ω ^ 2) = C + a / (c ^ 2 / Ω) * c ^ 2 := by
  have e : Real.sqrt (c ^ 2 * ‖(0 : E)‖ ^ 2 + Ω ^ 2) = Ω := by
    rw [norm_zero]; simp [Real.sqrt_sq hΩ.le]
  rw [e]
  refine ⟨by field_simp, by field_simp, by field_simp⟩

/-- IV.01.T02, the condition "`c > 0` is the limit of the rate of place at large wave numbers", for the
relation of first degree along one direction: the rate of place `c² κ / √(c² κ² + Ω²)` tends to `c`. -/
theorem sqrt_branch_rate_tends_to_bound (c Ω : ℝ) (hc : 0 < c) (hΩ : 0 < Ω) :
    Tendsto (fun κ : ℝ => c ^ 2 * κ / Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2)) atTop (𝓝 c) := by
  have hgap := AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_gap_tends_to_zero c Ω hc.ne'
  have hgap' : Tendsto (fun κ : ℝ => c - c ^ 2 * Ω ^ 2 / (c ^ 2 * κ ^ 2 + Ω ^ 2) / c) atTop (𝓝 c) := by
    have := (tendsto_const_nhds (x := c)).sub (hgap.div_const c)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgap' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with κ hκ
    have hpos : 0 < c ^ 2 * κ ^ 2 + Ω ^ 2 := by positivity
    have hs : 0 < Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2) := Real.sqrt_pos.2 hpos
    set S := Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2) with hS
    have hS2 : S ^ 2 = c ^ 2 * κ ^ 2 + Ω ^ 2 := Real.sq_sqrt hpos.le
    have hv0 : 0 ≤ c ^ 2 * κ / S := by positivity
    have hvc : c ^ 2 * κ / S ≤ c := by
      rw [div_le_iff₀ hs]
      have : c * κ ≤ S := by
        rw [hS]; apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg Ω]
      nlinarith
    have hid : c ^ 2 - (c ^ 2 * κ / S) ^ 2 = c ^ 2 * Ω ^ 2 / (c ^ 2 * κ ^ 2 + Ω ^ 2) := by
      rw [div_pow, hS2]; field_simp; ring
    rw [← hid]
    have key : c - c ^ 2 * κ / S ≤ (c ^ 2 - (c ^ 2 * κ / S) ^ 2) / c := by
      rw [le_div_iff₀ hc]
      nlinarith [mul_nonneg (sub_nonneg.2 hvc) hv0]
    linarith
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with κ hκ
    have hpos : 0 < c ^ 2 * κ ^ 2 + Ω ^ 2 := by positivity
    have hs : 0 < Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2) := Real.sqrt_pos.2 hpos
    rw [div_le_iff₀ hs]
    have : c * κ ≤ Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2) := by
      apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg Ω]
    nlinarith

/-- IV.01.T02, the condition "`c > 0` is the limit of the rate of place at large wave numbers", in any
dimension: the magnitude of the rate of place `c² k / ω(k)` of the relation `ω² = c² |k|² + Ω²` tends to
`c` as `|k|` grows without bound. -/
theorem sqrt_branch_rate_norm_tends_to_bound (c Ω : ℝ) (hc : 0 < c) (hΩ : 0 < Ω) :
    Tendsto (fun k : E => ‖(c ^ 2 / Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2)) • k‖)
      (Bornology.cobounded E) (𝓝 c) := by
  have h := (sqrt_branch_rate_tends_to_bound c Ω hc hΩ).comp (tendsto_norm_cobounded_atTop (E := E))
  refine h.congr fun k => ?_
  have hpos : 0 < c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2 := by positivity
  have hs : 0 < Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2) := Real.sqrt_pos.2 hpos
  simp only [Function.comp_apply]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  ring

end SqrtBranch

/-! ## Changes of scale (IV.07.T01, IV.07.C04) -/

/-- IV.07.T01 (3), the last sentence, with positive weights: on a cell of two states of equal positive
weight, the reading that is one on the first state and nought on the second has mean `1/2`, and its
square has mean `1/2`, not `1/4`; so the mean of a product of two readings over a cell is in general not
the product of their means. -/
theorem transported_product_differs_positive :
    ∃ p g h : Bool → ℝ, (∀ ω, 0 < p ω) ∧ (∑ ω, p ω * (g ω * h ω)) / ∑ ω, p ω
      ≠ ((∑ ω, p ω * g ω) / ∑ ω, p ω) * ((∑ ω, p ω * h ω) / ∑ ω, p ω) := by
  refine ⟨fun _ => 1 / 2, fun b => if b then 1 else 0, fun b => if b then 1 else 0,
    fun _ => by norm_num, ?_⟩
  norm_num

/-- IV.07.C04, the relation `1 / T_r(g)² = 1 / g² + c ln r` for every real coupling `g ≠ 0` on the domain
`1 + c g² ln r > 0`. -/
theorem truncated_flow_inverse_square (g c r : ℝ) (hg : g ≠ 0)
    (h : 0 < 1 + c * g ^ 2 * Real.log r) :
    1 / (g / Real.sqrt (1 + c * g ^ 2 * Real.log r)) ^ 2 = 1 / g ^ 2 + c * Real.log r := by
  rw [div_pow, Real.sq_sqrt h.le]
  field_simp

/-! ## Density without the bound (IV.08.X03) -/

/-- IV.08.X03, the remark "a step with `|s| < ln 3` has `i ≠ 0`, so `|F(s)| ≥ 1` on it": a non-zero step
`s = i ln 2 + j ln 3` with whole `i`, `j` and `|s| < ln 3` has `i ≠ 0`, and so `|i| ≥ 1`. -/
theorem small_step_first_coordinate (i j : ℤ) (hs : (i : ℝ) * Real.log 2 + j * Real.log 3 ≠ 0)
    (hlt : |(i : ℝ) * Real.log 2 + j * Real.log 3| < Real.log 3) : i ≠ 0 ∧ 1 ≤ |(i : ℝ)| := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hi : i ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, zero_add] at hs hlt
    have hj : j ≠ 0 := by rintro rfl; simp at hs
    rw [abs_mul, abs_of_pos h3] at hlt
    have : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    nlinarith
  exact ⟨hi, by exact_mod_cast Int.one_le_abs hi⟩

/-- IV.08.X03, the remark "by density there are arbitrarily small non-zero steps `s = i ln 2 + j ln 3`". -/
theorem arbitrarily_small_steps (ε : ℝ) (hε : 0 < ε) :
    ∃ i j : ℤ, (i : ℝ) * Real.log 2 + j * Real.log 3 ≠ 0
      ∧ |(i : ℝ) * Real.log 2 + j * Real.log 3| < ε := by
  obtain ⟨x, hx, h0, h1⟩ :=
    AbstractPhysics.AbstractStructure.DiscreteAndContinuous.log_group_dense.exists_between hε
  obtain ⟨i, j, hij⟩ := AddSubgroup.mem_closure_pair.1 hx
  refine ⟨i, j, ?_, ?_⟩
  · have : (i : ℝ) * Real.log 2 + j * Real.log 3 = x := by simpa [zsmul_eq_mul] using hij
    rw [this]; exact h0.ne'
  · have : (i : ℝ) * Real.log 2 + j * Real.log 3 = x := by simpa [zsmul_eq_mul] using hij
    rw [this, abs_of_pos h0]; exact h1

/-- IV.08.X03, the conclusion from the two remarks: for every `C` there is a step `s = i ln 2 + j ln 3` on
which the reading `F(s) = i` has `|F(s)| > C |s|`. -/
theorem dense_reading_exceeds_every_bound (C : ℝ) :
    ∃ i j : ℤ, C * |(i : ℝ) * Real.log 2 + j * Real.log 3| < |(i : ℝ)| := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨i, j, hne, hlt⟩ := arbitrarily_small_steps (min (Real.log 3) (1 / (|C| + 1)))
    (lt_min h3 (by positivity))
  refine ⟨i, j, ?_⟩
  obtain ⟨-, hi⟩ := small_step_first_coordinate i j hne (lt_of_lt_of_le hlt (min_le_left _ _))
  have h2 : |(i : ℝ) * Real.log 2 + j * Real.log 3| < 1 / (|C| + 1) :=
    lt_of_lt_of_le hlt (min_le_right _ _)
  have hC : 0 < |C| + 1 := by positivity
  rw [lt_div_iff₀ hC] at h2
  have : C * |(i : ℝ) * Real.log 2 + j * Real.log 3| ≤ |C| * |(i : ℝ) * Real.log 2 + j * Real.log 3| :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _)
  nlinarith [abs_nonneg ((i : ℝ) * Real.log 2 + j * Real.log 3)]


/-! ## The free zero and the lost sign, for an operator and its group (IV.01.T03) -/

section FreeZero

/-- IV.01.T03 for the operator `H` and its group, `H` an element of a complete normed algebra over the
complex numbers (in particular a bounded operator): adding a constant `C` to `H` multiplies the group
`e^{-itH/a}` by the one phase `e^{-itC/a}`, and the reading of second order `-H²/a²` is the same for `H`
and `-H`. -/
theorem shift_is_phase_of_group {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
    (H : 𝔸) (C a t : ℝ) :
    NormedSpace.exp ((-(Complex.I * (t / a)) : ℂ) • (H + (C : ℂ) • (1 : 𝔸)))
        = Complex.exp (-(Complex.I * (t * C / a))) • NormedSpace.exp ((-(Complex.I * (t / a)) : ℂ) • H)
      ∧ (-((a : ℂ) ^ 2)⁻¹) • (-H) ^ 2 = (-((a : ℂ) ^ 2)⁻¹) • H ^ 2 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  refine ⟨?_, by rw [neg_sq]⟩
  set z : ℂ := -(Complex.I * (t / a)) with hz
  have hcomm : Commute (z • H) (z • ((C : ℂ) • (1 : 𝔸))) := by
    apply Commute.smul_left
    apply Commute.smul_right
    exact (Commute.one_right H).smul_right _
  rw [smul_add, NormedSpace.exp_add_of_commute hcomm]
  have e1 : z • ((C : ℂ) • (1 : 𝔸)) = algebraMap ℂ 𝔸 (z * C) := by
    rw [smul_smul, Algebra.algebraMap_eq_smul_one]
  have e2 : z * C = -(Complex.I * (t * C / a)) := by rw [hz]; ring
  rw [e1, ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ, e2, Algebra.algebraMap_eq_smul_one,
    mul_smul_comm, mul_one]

/-- IV.01.T03, "adding a constant to `H` shifts every level and changes no difference of levels", for a
linear operator on any complex vector space: an eigenvector of `H` with the level `E` is an eigenvector of
`H + C` with the level `E + C`, and the difference of two shifted levels is the difference of the
levels. -/
theorem shift_moves_every_level {V : Type*} [AddCommGroup V] [Module ℂ V] (H : V →ₗ[ℂ] V) (C E E' : ℂ)
    (v : V) (hv : H v = E • v) :
    (H + C • (1 : V →ₗ[ℂ] V)) v = (E + C) • v ∧ (E + C) - (E' + C) = E - E' := by
  refine ⟨?_, by ring⟩
  simp [hv, add_smul]

end FreeZero

/-! ## A state of a field mode and a classical amplitude (IV.09.T02) -/

section FieldMode

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- IV.09.T02, the existence of a state of exactly `n` quanta: if the raising operator is the adjoint of
the lowering operator, `[a, a†] = 1`, and a unit state without quanta exists, then for every whole `n`
there is a unit state `ψ` with `a† a ψ = n ψ`. -/
theorem number_state_exists (a ad : V →ₗ[ℂ] V) (h : a * ad - ad * a = 1)
    (hadj : ∀ x y, inner ℂ (ad x) y = inner ℂ x (a y)) (ψ₀ : V) (h0 : a ψ₀ = 0) (hψ₀ : ‖ψ₀‖ = 1)
    (n : ℕ) : ∃ ψ : V, ‖ψ‖ = 1 ∧ (ad * a) ψ = (n : ℂ) • ψ := by
  have hc : ∀ x, a (ad x) = ad (a x) + x := by
    intro x
    have := congrArg (fun f : V →ₗ[ℂ] V => f x) h
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this, add_comm]
  have key : ∀ m : ℕ, ∃ φ : V, φ ≠ 0 ∧ ad (a φ) = (m : ℂ) • φ := by
    intro m
    induction m with
    | zero => exact ⟨ψ₀, by rintro rfl; simp at hψ₀, by simp [h0]⟩
    | succ m ih =>
      obtain ⟨φ, hφ, hN⟩ := ih
      have e : a (ad φ) = ((m : ℂ) + 1) • φ := by rw [hc, hN, add_smul, one_smul]
      refine ⟨ad φ, ?_, ?_⟩
      · intro hz
        have h1 : inner ℂ (ad φ) (ad φ) = ((m : ℂ) + 1) * inner ℂ φ φ := by
          rw [hadj, e, inner_smul_right]
        rw [hz, inner_zero_left] at h1
        have h2 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        rcases mul_eq_zero.1 h1.symm with h3 | h3
        · exact h2 h3
        · exact hφ (inner_self_eq_zero.1 h3)
      · rw [e, map_smul]; push_cast; rfl
  obtain ⟨φ, hφ, hN⟩ := key n
  have hn : ‖φ‖ ≠ 0 := norm_ne_zero_iff.2 hφ
  refine ⟨((‖φ‖ : ℂ)⁻¹) • φ, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hn]
  · rw [mul_apply_eq_comp, map_smul, map_smul, hN, smul_comm]

/-- IV.09.T02, the closing sentence: under the premises of the statement (the raising operator the
adjoint of the lowering operator, `[a, a†] = 1`, a unit state without quanta, the energy `c a† a` with
`c ≠ 0`), no map from the unit states of the mode to single classical amplitudes that preserves the mean
amplitude also preserves the energy. -/
theorem no_amplitude_map_keeps_energy (a ad : V →ₗ[ℂ] V) (h : a * ad - ad * a = 1)
    (hadj : ∀ x y, inner ℂ (ad x) y = inner ℂ x (a y)) (ψ₀ : V) (h0 : a ψ₀ = 0) (hψ₀ : ‖ψ₀‖ = 1)
    (c : ℝ) (hc : c ≠ 0) :
    ¬ ∃ Φ : V → ℂ, (∀ ψ : V, ‖ψ‖ = 1 → Φ ψ = inner ℂ ψ (a ψ))
      ∧ ∀ ψ : V, ‖ψ‖ = 1 →
        inner ℂ ψ (((c : ℂ) • (ad * a)) ψ) = (c : ℂ) * ((‖Φ ψ‖ ^ 2 : ℝ) : ℂ) := by
  rintro ⟨Φ, hmean, hen⟩
  obtain ⟨ψ, hψ, h1⟩ := number_state_exists a ad h hadj ψ₀ h0 hψ₀ 1
  have hadj' : ∀ x y, inner ℂ x (ad y) = inner ℂ (a x) y := by
    intro x y
    rw [← inner_conj_symm, hadj, inner_conj_symm]
  have hN : ∀ x y, inner ℂ ((ad * a) x) y = inner ℂ x ((ad * a) y) := by
    intro x y
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hadj, hadj']
  have h1' : (ad * a) ψ = ((1 : ℝ) : ℂ) • ψ := by simpa using h1
  refine PhaseOne.CoverageCorrespondences.number_state_energy_not_classical a ad h hN ψ hψ 1 c
    one_ne_zero hc h1' ?_
  rw [hen ψ hψ, hmean ψ hψ]

end FieldMode

/-! ## Integral weights and the response of a scale action, for linear maps in any dimension
(IV.08.C01), and the induced scale action on aggregated readings (IV.07.T03) -/

section LinearScaleAction

open PhaseOne.CoverageCorrespondences

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- IV.08.C01 for linear maps on a vector space of any dimension, the step "`P_k P_l = δ_{kl} P_k`": if
`F(r) = ∑_{k ∈ s} r^k P_k` composes, `F(r t) = F(r) F(t)`, for all `r`, `t` of an infinite set of non-zero
ratios, the coefficients annihilate one another and each is idempotent. -/
theorem projections_of_composition_linear (S : Set K) (hS : S.Infinite) (hS0 : ∀ x ∈ S, x ≠ 0)
    (s : Finset ℤ) (P : ℤ → V →ₗ[K] V)
    (hcomp : ∀ r ∈ S, ∀ t ∈ S,
      ∑ k ∈ s, (r * t) ^ k • P k = (∑ k ∈ s, r ^ k • P k) * ∑ k ∈ s, t ^ k • P k) :
    ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0 := by
  classical
  have step1 : ∀ t ∈ S, ∀ i ∈ s, t ^ i • P i - ∑ j ∈ s, t ^ j • (P i * P j) = 0 := by
    intro t ht
    apply laurent_module_coefficients_zero_on S hS hS0 s
    intro r hr
    have h := hcomp r hr t ht
    have e1 : ∑ k ∈ s, (r * t) ^ k • P k = ∑ k ∈ s, r ^ k • (t ^ k • P k) :=
      Finset.sum_congr rfl fun k _ => by rw [mul_zpow, smul_smul]
    have e2 : (∑ k ∈ s, r ^ k • P k) * (∑ j ∈ s, t ^ j • P j)
        = ∑ k ∈ s, r ^ k • ∑ j ∈ s, t ^ j • (P k * P j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm]
    rw [e1, e2] at h
    have : ∑ k ∈ s, r ^ k • (t ^ k • P k - ∑ j ∈ s, t ^ j • (P k * P j))
        = ∑ k ∈ s, r ^ k • (t ^ k • P k) - ∑ k ∈ s, r ^ k • ∑ j ∈ s, t ^ j • (P k * P j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_sub]
    rw [this, h, sub_self]
  intro i hi
  have step2 : ∀ j ∈ s, (if i = j then P i else 0) - P i * P j = 0 := by
    apply laurent_module_coefficients_zero_on S hS hS0 s
    intro t ht
    have h := step1 t ht i hi
    have e : ∑ j ∈ s, t ^ j • ((if i = j then P i else 0) - P i * P j)
        = t ^ i • P i - ∑ j ∈ s, t ^ j • (P i * P j) := by
      have : ∑ j ∈ s, t ^ j • (if i = j then P i else 0) = t ^ i • P i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne
          simp [Ne.symm hne]
        · intro h'
          exact absurd hi h'
      rw [← this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_sub]
    rw [e, h]
  intro j hj
  have := step2 j hj
  rw [sub_eq_zero] at this
  exact this.symm

/-- IV.08.C01 for linear maps in any dimension, the step "`F(1) = 1` is `∑ P_k = 1`". -/
theorem sum_projections_of_unit_linear (s : Finset ℤ) (P : ℤ → V →ₗ[K] V)
    (h1 : ∑ k ∈ s, (1 : K) ^ k • P k = 1) : ∑ k ∈ s, P k = 1 := by
  simpa using h1

/-- IV.08.C01 for linear maps in any dimension, the step "the values of `F` on an infinite set of ratios
determine its coefficients `P_k`, and so the weights": if two scale actions `∑_{k ∈ s} r^k P_k` and
`∑_{k ∈ s'} r^k P'_k`, all of whose listed coefficients are not nought, agree on an infinite set of
non-zero ratios, the sets of weights are the same and so are the coefficients. -/
theorem occupied_weights_determined_linear (S : Set K) (hS : S.Infinite) (hS0 : ∀ x ∈ S, x ≠ 0)
    (s s' : Finset ℤ) (P P' : ℤ → V →ₗ[K] V) (hP : ∀ k ∈ s, P k ≠ 0) (hP' : ∀ k ∈ s', P' k ≠ 0)
    (h : ∀ r ∈ S, ∑ k ∈ s, r ^ k • P k = ∑ k ∈ s', r ^ k • P' k) :
    s = s' ∧ ∀ k ∈ s, P k = P' k := by
  classical
  have ext : ∀ (t : Finset ℤ) (R : ℤ → V →ₗ[K] V) (r : K), t ⊆ s ∪ s' →
      ∑ k ∈ s ∪ s', r ^ k • (if k ∈ t then R k else 0) = ∑ k ∈ t, r ^ k • R k := by
    intro t R r ht
    rw [← Finset.sum_subset ht (fun k _ hk => by simp [hk])]
    exact Finset.sum_congr rfl fun k hk => by simp [hk]
  have key : ∀ k ∈ s ∪ s', (if k ∈ s then P k else 0) - (if k ∈ s' then P' k else 0) = 0 := by
    apply laurent_module_coefficients_zero_on S hS hS0 (s ∪ s')
    intro r hr
    simp_rw [smul_sub]
    rw [Finset.sum_sub_distrib, ext s P r Finset.subset_union_left,
      ext s' P' r Finset.subset_union_right, h r hr, sub_self]
  have hss : s = s' := by
    ext k
    constructor
    · intro hk
      by_contra hk'
      have := key k (Finset.mem_union_left _ hk)
      simp only [hk, hk', ite_true, ite_false, sub_zero] at this
      exact hP k hk this
    · intro hk
      by_contra hk'
      have := key k (Finset.mem_union_right _ hk)
      simp only [hk, hk', ite_true, ite_false, zero_sub, neg_eq_zero] at this
      exact hP' k hk this
  refine ⟨hss, fun k hk => ?_⟩
  have := key k (Finset.mem_union_left _ hk)
  have hk' : k ∈ s' := hss ▸ hk
  simp only [hk, hk', ite_true] at this
  exact sub_eq_zero.1 this

/-- IV.08.C01 for linear maps in any dimension, the step "the projections are the Lagrange polynomials of
the generator `∑ k P_k`": over a field of characteristic zero, for complementary projections that
annihilate one another, the Lagrange polynomial of the weight `k`, evaluated at the generator, is `P_k`. -/
theorem projection_from_generator_linear [CharZero K] (s : Finset ℤ) (P : ℤ → V →ₗ[K] V)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) (h1 : ∑ k ∈ s, P k = 1)
    (k : ℤ) (hk : k ∈ s) :
    Polynomial.aeval (∑ l ∈ s, (l : K) • P l) (Lagrange.basis s (fun j : ℤ => (j : K)) k) = P k := by
  classical
  have hpow : ∀ d : ℕ, (∑ l ∈ s, (l : K) • P l) ^ d = ∑ l ∈ s, ((l : K) ^ d) • P l := by
    intro d
    induction d with
    | zero => simpa using h1.symm
    | succ d ih =>
      rw [pow_succ, ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [smul_mul_assoc, mul_smul_comm, hP i hi i hi, smul_smul, pow_succ]
        simp
      · intro j hj hne
        rw [smul_mul_assoc, mul_smul_comm, hP i hi j hj]
        simp [Ne.symm hne]
      · intro h'
        exact absurd hi h'
  have haeval : ∀ p : Polynomial K,
      Polynomial.aeval (∑ l ∈ s, (l : K) • P l) p = ∑ l ∈ s, p.eval (l : K) • P l := by
    intro p
    rw [Polynomial.aeval_eq_sum_range]
    simp_rw [hpow, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul, Polynomial.eval_eq_sum_range]
  have hinj : Set.InjOn (fun j : ℤ => (j : K)) s := fun a _ b _ h => by simpa using h
  rw [haeval, Finset.sum_eq_single k]
  · rw [Lagrange.eval_basis_self hinj hk, one_smul]
  · intro j hj hne
    rw [Lagrange.eval_basis_of_ne (Ne.symm hne) hj, zero_smul]
  · intro h'; exact absurd hk h'

/-- IV.07.T03, the step "an induced scale action exists on the aggregated readings": if the kernel of the
linear aggregation `A` is invariant under every `P_k`, there are linear maps `Q_k` of the aggregated
readings (the image of `A`) with `Q_k A = A P_k`; the family `∑ r^k Q_k` is then carried by `A` from
`F(r) = ∑ r^k P_k` for every `r`, and the `Q_k` annihilate one another, are idempotent and add to the
identity when the `P_k` do: the induced maps form a scale action of the same form. -/
theorem induced_scale_action (s : Finset ℤ) (P : ℤ → V →ₗ[K] V) (A : V →ₗ[K] W)
    (hinv : ∀ k ∈ s, ∀ x : V, A x = 0 → A (P k x) = 0) :
    ∃ Q : ℤ → LinearMap.range A →ₗ[K] LinearMap.range A,
      (∀ k ∈ s, ∀ x : V, Q k (A.rangeRestrict x) = A.rangeRestrict (P k x))
      ∧ (∀ (r : K) (x : V), (∑ k ∈ s, r ^ k • Q k) (A.rangeRestrict x)
          = A.rangeRestrict ((∑ k ∈ s, r ^ k • P k) x))
      ∧ ((∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0)
          → ∀ i ∈ s, ∀ j ∈ s, Q i * Q j = if i = j then Q i else 0)
      ∧ (∑ k ∈ s, P k = 1 → ∑ k ∈ s, Q k = 1) := by
  classical
  obtain ⟨g, hg⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have hgx : ∀ y, A.rangeRestrict (g y) = y := fun y => LinearMap.congr_fun hg y
  have hsurj : Function.Surjective A.rangeRestrict := A.surjective_rangeRestrict
  set Q : ℤ → LinearMap.range A →ₗ[K] LinearMap.range A :=
    fun k => A.rangeRestrict ∘ₗ P k ∘ₗ g with hQ
  have hQk : ∀ k ∈ s, ∀ x : V, Q k (A.rangeRestrict x) = A.rangeRestrict (P k x) := by
    intro k hk x
    show A.rangeRestrict (P k (g (A.rangeRestrict x))) = A.rangeRestrict (P k x)
    have h0 : A (g (A.rangeRestrict x) - x) = 0 := by
      have := congrArg Subtype.val (hgx (A.rangeRestrict x))
      rw [map_sub, sub_eq_zero]
      simpa using this
    have h1 := hinv k hk _ h0
    rw [map_sub, map_sub, sub_eq_zero] at h1
    exact Subtype.ext (by simpa using h1)
  refine ⟨Q, hQk, ?_, ?_, ?_⟩
  · intro r x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun k hk => by rw [hQk k hk]
  · intro hP i hi j hj
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [mul_apply_eq_comp, hQk j hj, hQk i hi]
    have := congrArg (fun f : V →ₗ[K] V => f x) (hP i hi j hj)
    simp only [mul_apply_eq_comp] at this
    rw [this]
    split_ifs
    · rw [hQk i hi]
    · simp
  · intro h1
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [LinearMap.sum_apply, Finset.sum_congr rfl fun k hk => hQk k hk x, ← map_sum,
      ← LinearMap.sum_apply, h1]
    rfl

end LinearScaleAction

/-! ## The exact evolution of the samples composes (after IV.08.T05) -/

/-- After IV.08.T05, the step "`V_t = F U_t F⁻¹` is an evolution of the samples": for a family `U_t` of
maps of the pairs of a displacement and its rate in the span of the waves of the first band that
composes, `U_s U_t = U_{s+t}`, there are maps `V_t` of pairs of sequences with `F U_t = V_t F` for every
`t`, and they compose on the image of the sampling `F`. -/
theorem exact_sample_evolution_composes (a : ℝ) (ha : a ≠ 0)
    (U : ℝ → PhaseOne.CoverageCorrespondences.firstBandSpan a
      × PhaseOne.CoverageCorrespondences.firstBandSpan a
      → PhaseOne.CoverageCorrespondences.firstBandSpan a
      × PhaseOne.CoverageCorrespondences.firstBandSpan a)
    (hU : ∀ s t g, U s (U t g) = U (s + t) g) :
    ∃ V : ℝ → (ℤ → ℝ) × (ℤ → ℝ) → (ℤ → ℝ) × (ℤ → ℝ),
      (∀ (t : ℝ) (g : PhaseOne.CoverageCorrespondences.firstBandSpan a
          × PhaseOne.CoverageCorrespondences.firstBandSpan a), V t (PhaseOne.CoverageCorrespondences.chainSampling a g.1,
            PhaseOne.CoverageCorrespondences.chainSampling a g.2)
          = (PhaseOne.CoverageCorrespondences.chainSampling a (U t g).1,
            PhaseOne.CoverageCorrespondences.chainSampling a (U t g).2))
      ∧ ∀ (s t : ℝ) (g : PhaseOne.CoverageCorrespondences.firstBandSpan a
          × PhaseOne.CoverageCorrespondences.firstBandSpan a), V s (V t (PhaseOne.CoverageCorrespondences.chainSampling a g.1,
            PhaseOne.CoverageCorrespondences.chainSampling a g.2))
          = V (s + t) (PhaseOne.CoverageCorrespondences.chainSampling a g.1,
            PhaseOne.CoverageCorrespondences.chainSampling a g.2) := by
  choose V hV using fun t => PhaseOne.CoverageCorrespondences.exact_sample_evolution a ha (U t)
  refine ⟨V, hV, fun s t g => ?_⟩
  rw [hV t g, hV s (U t g), hU, hV (s + t) g]

/-! ## The rate of place of a relation that depends on the magnitude of the wave number (IV.01.D01) -/

section RadialRelation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- IV.01.D01, the step "the rate of place of a packet is `∇_k ω`, of the form `(u(|k|) / |k|) k` with
`u = ω'` and `u(0) = 0`": for a relation `ω(k) = w(|k|)` whose profile `w` has the derivative `u` on
`[0, ∞)` (one-sided at nought) with `u 0 = 0`, the gradient of `ω` at every `k` is `(u(|k|) / |k|) k`. -/
theorem radial_relation_gradient (w u : ℝ → ℝ)
    (hw : ∀ r : ℝ, 0 ≤ r → HasDerivWithinAt w (u r) (Set.Ici 0) r) (hu0 : u 0 = 0) (k : E) :
    HasFDerivAt (fun κ : E => w ‖κ‖) (innerSL ℝ ((u ‖k‖ / ‖k‖) • k)) k := by
  by_cases hk : k = 0
  · subst hk
    have h0 := hw 0 le_rfl
    rw [hu0, hasDerivWithinAt_iff_isLittleO] at h0
    have ht : Tendsto (fun κ : E => ‖κ‖) (𝓝 0) (𝓝[Set.Ici 0] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun κ => norm_nonneg κ⟩
      have := (continuous_norm (E := E)).tendsto 0
      simpa using this
    have h1 := h0.comp_tendsto ht
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [norm_zero, zero_add]
    refine (h1.congr_left ?_).trans_isBigO ?_
    · intro κ; simp
    · simp only [Function.comp_def, sub_zero]
      exact (Asymptotics.isBigO_refl _ _).norm_left
  · have hpos : 0 < ‖k‖ := norm_pos_iff.2 hk
    have hn : HasFDerivAt (fun κ : E => ‖κ‖) ((1 / (2 * Real.sqrt (‖k‖ ^ 2))) • (2 • innerSL ℝ k)) k := by
      have h := (hasStrictFDerivAt_norm_sq k).hasFDerivAt.sqrt (by positivity)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun κ => ?_)
      simp [Real.sqrt_sq (norm_nonneg κ)]
    have hd : HasDerivAt w (u ‖k‖) ‖k‖ := (hw ‖k‖ hpos.le).hasDerivAt (Ici_mem_nhds hpos)
    have h := hd.comp_hasFDerivAt k hn
    have e : innerSL ℝ ((u ‖k‖ / ‖k‖) • k)
        = u ‖k‖ • (1 / (2 * Real.sqrt (‖k‖ ^ 2))) • (2 • innerSL ℝ k) := by
      ext y
      simp [Real.sqrt_sq hpos.le]
      field_simp
    rw [e]
    exact h

end RadialRelation

/-! ## The slow-body force and energies homogeneous in the momentum (IV.05.T02 and the text after it) -/

section MomentumIntegrals

/-- IV.05.T02, the step "the slow-body values follow from a Gaussian integral": for slow bodies with the
energy `N (E₀ + c² |p|² / (2 E₀))` and the momentum states counted by the volume of the space of momenta
of three dimensions, the sum over states is `e^{-β E₀ N} (π / (β N c² / (2 E₀)))^{3/2}`, so that
`ln z = -β E₀ N - (3/2) ln N + const` with the constant `(3/2) ln (2 π E₀ / (β c²))`. -/
theorem slow_body_partition (β E₀ c N : ℝ) (hβ : 0 < β) (hE : 0 < E₀) (hc : c ≠ 0) (hN : 0 < N) :
    ∫ p : EuclideanSpace ℝ (Fin 3), Real.exp (-(β * N * (E₀ + c ^ 2 * ‖p‖ ^ 2 / (2 * E₀))))
        = Real.exp (-(β * E₀ * N)) * (Real.pi / (β * N * c ^ 2 / (2 * E₀))) ^ ((3 : ℝ) / 2)
      ∧ Real.log (∫ p : EuclideanSpace ℝ (Fin 3),
            Real.exp (-(β * N * (E₀ + c ^ 2 * ‖p‖ ^ 2 / (2 * E₀)))))
        = -(β * E₀ * N) - 3 / 2 * Real.log N + 3 / 2 * Real.log (2 * Real.pi * E₀ / (β * c ^ 2)) := by
  have hc2 : 0 < c ^ 2 := by positivity
  have hb : 0 < β * N * c ^ 2 / (2 * E₀) := by positivity
  have h1 : ∫ p : EuclideanSpace ℝ (Fin 3), Real.exp (-(β * N * (E₀ + c ^ 2 * ‖p‖ ^ 2 / (2 * E₀))))
      = Real.exp (-(β * E₀ * N)) * (Real.pi / (β * N * c ^ 2 / (2 * E₀))) ^ ((3 : ℝ) / 2) := by
    have e : ∀ p : EuclideanSpace ℝ (Fin 3),
        Real.exp (-(β * N * (E₀ + c ^ 2 * ‖p‖ ^ 2 / (2 * E₀))))
          = Real.exp (-(β * E₀ * N)) * Real.exp (-(β * N * c ^ 2 / (2 * E₀)) * ‖p‖ ^ 2) := by
      intro p
      rw [← Real.exp_add]
      congr 1
      field_simp
      ring
    simp_rw [e]
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    simp
  refine ⟨h1, ?_⟩
  rw [h1, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
    Real.log_rpow (by positivity)]
  have e2 : Real.pi / (β * N * c ^ 2 / (2 * E₀)) = 2 * Real.pi * E₀ / (β * c ^ 2) / N := by
    field_simp
  rw [e2, Real.log_div (by positivity) hN.ne']
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The text after IV.05.T02, the step "`z ∝ (β N)^{-n/d}`" for an energy homogeneous of positive degree
`d` in the momentum, on the whole space of momenta of `n` dimensions with its Lebesgue measure: the sum
over states at the parameter `l = β N` is `l^{-n/d}` times the sum at the parameter one. -/
theorem homogeneous_energy_partition (μ : Measure E) [μ.IsAddHaarMeasure] (ε : E → ℝ) (d : ℝ)
    (hd : 0 < d) (hom : ∀ (l : ℝ) (p : E), 0 < l → ε (l • p) = l ^ d * ε p) (l : ℝ) (hl : 0 < l) :
    ∫ p, Real.exp (-(l * ε p)) ∂μ
      = l ^ (-((Module.finrank ℝ E : ℝ) / d)) * ∫ p, Real.exp (-ε p) ∂μ := by
  have hR : 0 < l ^ (1 / d) := Real.rpow_pos_of_pos hl _
  have e : ∀ p : E, Real.exp (-(l * ε p)) = (fun q : E => Real.exp (-ε q)) (l ^ (1 / d) • p) := by
    intro p
    simp only
    rw [hom _ p hR, ← Real.rpow_mul hl.le, one_div, inv_mul_cancel₀ hd.ne', Real.rpow_one]
  simp_rw [e]
  rw [Measure.integral_comp_smul μ (fun q : E => Real.exp (-ε q)) (l ^ (1 / d))]
  rw [abs_of_pos (inv_pos.2 (pow_pos hR _)), smul_eq_mul]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le, ← Real.rpow_neg hl.le]
  congr 1
  field_simp

/-- The text after IV.05.T02, the step "`U = n / (d β)` does not depend on `N`": for an energy homogeneous
of positive degree `d` in the momentum, with a convergent positive sum over states, the mean energy
`U = -∂_β ln z` at the clock rate `N > 0` is `n / (d β)`, the same for every `N`. -/
theorem homogeneous_energy_mean (μ : Measure E) [μ.IsAddHaarMeasure] (ε : E → ℝ) (d : ℝ)
    (hd : 0 < d) (hom : ∀ (l : ℝ) (p : E), 0 < l → ε (l • p) = l ^ d * ε p)
    (hz : 0 < ∫ p, Real.exp (-ε p) ∂μ) (N β : ℝ) (hN : 0 < N) (hβ : 0 < β) :
    HasDerivAt (fun b : ℝ => -Real.log (∫ p, Real.exp (-(b * N * ε p)) ∂μ))
      ((Module.finrank ℝ E : ℝ) / (d * β)) β := by
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hn
  have hev : (fun b : ℝ => -Real.log (∫ p, Real.exp (-(b * N * ε p)) ∂μ))
      =ᶠ[𝓝 β] fun b : ℝ => n / d * Real.log (b * N) - Real.log (∫ p, Real.exp (-ε p) ∂μ) := by
    filter_upwards [Ioi_mem_nhds hβ] with b hb
    have hb' : 0 < b * N := mul_pos hb hN
    rw [homogeneous_energy_partition μ ε d hd hom (b * N) hb',
      Real.log_mul (Real.rpow_pos_of_pos hb' _).ne' hz.ne', Real.log_rpow hb']
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have h1 : HasDerivAt (fun b : ℝ => Real.log (b * N)) (N / (β * N)) β :=
    ((hasDerivAt_id β).mul_const N).log (mul_pos hβ hN).ne' |>.congr_deriv (by simp)
  have h2 := (h1.const_mul (n / d)).sub_const (Real.log (∫ p, Real.exp (-ε p) ∂μ))
  refine h2.congr_deriv ?_
  field_simp

end MomentumIntegrals

/-! ## The four values of the rule with equal calibrated parts (IV.05.X02) -/

/-- Bounds of the inverse of a square root from bounds of the squares. -/
theorem inv_sqrt_between (A lo hi : ℝ) (hA : 0 < A) (hhi : 0 < hi)
    (h1 : 1 < A * hi ^ 2) (h2 : A * lo ^ 2 < 1) :
    lo < 1 / Real.sqrt A ∧ 1 / Real.sqrt A < hi := by
  have hs : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
  have hsq : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA.le
  constructor
  · rw [lt_div_iff₀ hs]
    by_contra hcon
    push Not at hcon
    have : 1 ≤ (lo * Real.sqrt A) ^ 2 := by nlinarith
    rw [mul_pow, hsq] at this
    linarith
  · rw [div_lt_iff₀ hs]
    by_contra hcon
    push Not at hcon
    have : (hi * Real.sqrt A) ^ 2 ≤ 1 := by nlinarith [mul_pos hhi hs]
    rw [mul_pow, hsq] at this
    linarith

/-- IV.05.X02, the four values: with the exact exterior gradient `K / √(r⁴ - K²)`, a source of strength
`K = 1` taken as `n` equal calibrated parts at one place gives at `r = 1.2` the value
`n (K/n) / √(r⁴ - (K/n)²)`, which is `0.965`, `0.741`, `0.705`, `0.694` to three places for
`n = 1, 2, 4, 100`. -/
theorem equal_parts_four_values :
    |1 * ((1 / 1 : ℝ) / Real.sqrt ((12 / 10) ^ 4 - (1 / 1) ^ 2)) - 965 / 1000| < 1 / 2000
      ∧ |2 * ((1 / 2 : ℝ) / Real.sqrt ((12 / 10) ^ 4 - (1 / 2) ^ 2)) - 741 / 1000| < 1 / 2000
      ∧ |4 * ((1 / 4 : ℝ) / Real.sqrt ((12 / 10) ^ 4 - (1 / 4) ^ 2)) - 705 / 1000| < 1 / 2000
      ∧ |100 * ((1 / 100 : ℝ) / Real.sqrt ((12 / 10) ^ 4 - (1 / 100) ^ 2)) - 694 / 1000| < 1 / 2000 := by
  have e : ∀ (m A : ℝ), m ≠ 0 → m * ((1 / m) / Real.sqrt A) = 1 / Real.sqrt A := by
    intro m A hm; field_simp
  rw [e 1 _ (by norm_num), e 2 _ (by norm_num), e 4 _ (by norm_num), e 100 _ (by norm_num)]
  obtain ⟨a1, a2⟩ := inv_sqrt_between ((12 / 10) ^ 4 - (1 / 1) ^ 2) (96511 / 100000) (96512 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b1, b2⟩ := inv_sqrt_between ((12 / 10) ^ 4 - (1 / 2) ^ 2) (74051 / 100000) (74053 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c1, c2⟩ := inv_sqrt_between ((12 / 10) ^ 4 - (1 / 4) ^ 2) (70515 / 100000) (70516 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d1, d2⟩ := inv_sqrt_between ((12 / 10) ^ 4 - (1 / 100) ^ 2) (69445 / 100000) (69447 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

/-! ## A chain, changed by whole factors (IV.07.C03) -/

/-- The weight of a chain of `b + 1` successive bonds `e^{K s s'}` between the end variables `s`, `s'`,
summed over the `b` variables between the ends, each over the values `1` and `-1`: the sum over the last
variable between the ends of the weight of the first `b` bonds times the last bond. -/
noncomputable def chainBondSum (K : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, s, s' => Real.exp (K * s * s')
  | b + 1, s, s' => chainBondSum K b s 1 * Real.exp (K * 1 * s')
      + chainBondSum K b s (-1) * Real.exp (K * (-1) * s')

/-- IV.07.C03, the step "in the product of `b` successive bonds, summed over the `b - 1` variables
between the ends, what remains is `2^{b-1} cosh^b K (1 + t^b s₀ s_b)`", with `t = tanh K`: for end
variables `±1`, the weight of `b + 1` bonds summed over the `b` variables between the ends is
`2^b cosh^{b+1} K (1 + t^{b+1} s s')`. -/
theorem chain_bond_sum (K : ℝ) (b : ℕ) (s s' : ℝ) (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) :
    chainBondSum K b s s'
      = 2 ^ b * Real.cosh K ^ (b + 1) * (1 + Real.tanh K ^ (b + 1) * s * s') := by
  have hcosh : Real.cosh K ≠ 0 := (Real.cosh_pos K).ne'
  have bond : ∀ x y : ℝ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) →
      Real.exp (K * x * y) = Real.cosh K * (1 + Real.tanh K * x * y) := by
    intro x y hx hy
    have hp : Real.exp K = Real.cosh K * (1 + Real.tanh K) := by
      rw [Real.tanh_eq_sinh_div_cosh, mul_add, mul_one, mul_div_cancel₀ _ hcosh, Real.cosh_add_sinh]
    have hm : Real.exp (-K) = Real.cosh K * (1 - Real.tanh K) := by
      rw [Real.tanh_eq_sinh_div_cosh, mul_sub, mul_one, mul_div_cancel₀ _ hcosh, Real.cosh_sub_sinh]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [show K * 1 * 1 = K by ring, hp]; ring
    · rw [show K * 1 * -1 = -K by ring, hm]; ring
    · rw [show K * -1 * 1 = -K by ring, hm]; ring
    · rw [show K * -1 * -1 = K by ring, hp]; ring
  induction b generalizing s' with
  | zero =>
    rw [chainBondSum, bond s s' hs hs']
    ring
  | succ b ih =>
    rw [chainBondSum, ih 1 (Or.inl rfl), ih (-1) (Or.inr rfl), bond 1 s' (Or.inl rfl) hs',
      bond (-1) s' (Or.inr rfl) hs']
    ring

/-- IV.07.C03, the last sentence of the paragraph on a flow, "for `K < 0` there is no real
continuation": for `K < 0`, with `t = tanh K`, no family of changes `Φ_l`, for every positive factor `l`,
with values of modulus below one at `t`, is the power `x^n` at whole factors and composes at `t`; the
change by the factor one half would have to invert the change by the factor two. -/
theorem chain_no_continuation_negative (K : ℝ) (hK : K < 0) :
    ¬ ∃ Φ : ℝ → ℝ → ℝ,
      (∀ l : ℝ, 0 < l → |Φ l (Real.tanh K)| < 1)
      ∧ (∀ n : ℕ, 0 < n → ∀ x : ℝ, |x| < 1 → Φ n x = x ^ n)
      ∧ ∀ l : ℝ, 0 < l → ∀ m : ℝ, 0 < m → Φ l (Φ m (Real.tanh K)) = Φ (l * m) (Real.tanh K) := by
  rintro ⟨Φ, hmap, hwhole, hcomp⟩
  have ht : Real.tanh K < 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.2 hK) (Real.cosh_pos K)
  have ht1 : |Real.tanh K| < 1 := by
    rw [abs_lt]; exact ⟨Real.neg_one_lt_tanh K, Real.tanh_lt_one K⟩
  have h1 := hcomp 2 (by norm_num) (1 / 2) (by norm_num)
  have h2 := hwhole 2 (by norm_num) _ (hmap (1 / 2) (by norm_num))
  have h3 := hwhole 1 (by norm_num) _ ht1
  simp only [Nat.cast_ofNat, Nat.cast_one, pow_one] at h2 h3
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, h3, h2] at h1
  nlinarith [sq_nonneg (Φ (1 / 2) (Real.tanh K))]

/-! ## Composition alone does not give integral weights (IV.08.X02) -/

/-- IV.08.X02, the remark "single-valuedness alone does not suffice: `|z|^{1/2}` is single-valued and
multiplicative there": the function `z ↦ |z|^{1/2}` of the complex numbers is multiplicative, and it is
not `z ↦ z^k` for any whole `k`. -/
theorem sqrt_modulus_multiplicative_not_integral :
    (∀ z w : ℂ, Real.sqrt ‖z * w‖ = Real.sqrt ‖z‖ * Real.sqrt ‖w‖)
      ∧ ¬ ∃ k : ℤ, ∀ z : ℂ, z ≠ 0 → ((Real.sqrt ‖z‖ : ℝ) : ℂ) = z ^ k := by
  refine ⟨fun z w => by rw [norm_mul, Real.sqrt_mul (norm_nonneg z)], ?_⟩
  rintro ⟨k, hk⟩
  have h4 := congrArg norm (hk 4 (by norm_num))
  have hs : Real.sqrt ‖(4 : ℂ)‖ = 2 := by
    rw [show ‖(4 : ℂ)‖ = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs, norm_zpow] at h4
  have h5 : (2 : ℝ) ^ (1 : ℤ) = (2 : ℝ) ^ (2 * k) := by
    rw [zpow_mul, zpow_one]
    norm_num at h4 ⊢
    exact h4
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h5
  omega

/-! ## Exponents against the logarithm: every prime (IV.08.T04) -/

/-- IV.08.T04, the step "no single exponent extends continuously to the positive reals", for every prime
`p`: the ratios `(p^n + 1) / p^n` tend to one, their exponent of `p` is `-n`, and no function of the reals
that is continuous at one gives the exponent of `p` of every positive rational. -/
theorem no_exponent_extends_continuously (p : ℕ) [hp : Fact p.Prime] :
    Tendsto (fun n : ℕ => (((p : ℚ) ^ n + 1) / (p : ℚ) ^ n : ℚ)) atTop (𝓝 1)
      ∧ (∀ n : ℕ, 0 < n → padicValRat p (((p : ℚ) ^ n + 1) / (p : ℚ) ^ n) = -(n : ℤ))
      ∧ ¬ ∃ f : ℝ → ℝ, ContinuousAt f 1
          ∧ ∀ q : ℚ, 0 < q → f (q : ℝ) = (padicValRat p q : ℝ) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hval : ∀ n : ℕ, 0 < n → padicValRat p (((p : ℚ) ^ n + 1) / (p : ℚ) ^ n) = -(n : ℤ) := by
    intro n hn
    have hne : ((p : ℚ) ^ n + 1) ≠ 0 := by positivity
    rw [padicValRat.div hne (pow_ne_zero n hp0), padicValRat.pow, padicValRat.self hp.out.one_lt]
    have h0 : padicValRat p ((p : ℚ) ^ n + 1) = 0 := by
      have e : ((p : ℚ) ^ n + 1) = ((p ^ n + 1 : ℕ) : ℚ) := by push_cast; ring
      rw [e, padicValRat.of_nat]
      have : ¬ p ∣ p ^ n + 1 := by
        intro hdvd
        have h1 : p ∣ p ^ n := dvd_pow_self p hn.ne'
        have h2 : p ∣ 1 := (Nat.dvd_add_right h1).1 hdvd
        exact hp.out.one_lt.ne' (Nat.dvd_one.1 h2)
      exact_mod_cast multiplicity_eq_zero_of_not_dvd this
    rw [h0]; ring
  have htend : Tendsto (fun n : ℕ => (((p : ℚ) ^ n + 1) / (p : ℚ) ^ n : ℚ)) atTop (𝓝 1) := by
    have e : (fun n : ℕ => (((p : ℚ) ^ n + 1) / (p : ℚ) ^ n : ℚ)) = fun n : ℕ => 1 + ((p : ℚ)⁻¹) ^ n := by
      funext n
      rw [add_div, div_self (pow_ne_zero n hp0), inv_pow, one_div]
    rw [e]
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℚ)⁻¹) (by positivity)
      (inv_lt_one_of_one_lt₀ hp1)
    simpa using h.const_add 1
  refine ⟨htend, hval, ?_⟩
  rintro ⟨f, hf, hfq⟩
  have h1 : f 1 = 0 := by
    have := hfq 1 one_pos
    simpa using this
  have hreal : Tendsto (fun n : ℕ => ((((p : ℚ) ^ n + 1) / (p : ℚ) ^ n : ℚ) : ℝ)) atTop (𝓝 1) := by
    have := (Rat.continuous_coe_real.tendsto 1).comp htend
    simpa [Function.comp_def] using this
  have hcomp := hf.tendsto.comp hreal
  rw [h1] at hcomp
  have hev : ∀ᶠ n : ℕ in atTop, |f ((((p : ℚ) ^ n + 1) / (p : ℚ) ^ n : ℚ) : ℝ)| < 1 := by
    have := hcomp.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    filter_upwards [this] with n hn
    simpa [Real.dist_eq] using hn
  obtain ⟨n, hn1, hn2⟩ := (hev.and (eventually_ge_atTop 1)).exists
  have hpos : (0 : ℚ) < ((p : ℚ) ^ n + 1) / (p : ℚ) ^ n := by positivity
  rw [hfq _ hpos, hval n hn2] at hn1
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn2
  simp only [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast] at hn1
  linarith

/-! ## Marginals and joint readings (IV.09.T03 (1)) -/

/-- IV.09.T03 (1), the remark "the joint reading `⟨N₁ N₂⟩` differs for every `g`": in the equal mixture
of the occupations `(0,0)`, `(1,1)` the mean of the product of the two occupations is `1/2`, and in that
of `(0,1)`, `(1,0)` it is nought. -/
theorem mixtures_joint_occupation_differ :
    ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
        AbstractPhysics.QuantumPhysics.QuantumFieldTheory.mixA a b * ((a : ℝ) * b) = 1 / 2
      ∧ ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
        AbstractPhysics.QuantumPhysics.QuantumFieldTheory.mixB a b * ((a : ℝ) * b) = 0 := by
  constructor <;>
    simp [Finset.sum_range_succ, AbstractPhysics.QuantumPhysics.QuantumFieldTheory.mixA,
      AbstractPhysics.QuantumPhysics.QuantumFieldTheory.mixB]

/-! ## Finite observation and the type of a spectrum (IV.08.T07) -/

section FiniteObservation

/-- IV.08.T07 (2), the remark "two levels of equal weight at the distance `Δ` have return amplitude zero
at `t = π a / Δ`". -/
theorem two_levels_return_zero (E Δ a : ℝ) (hΔ : Δ ≠ 0) (ha : a ≠ 0) :
    (1 / 2 : ℂ) * Complex.exp (Complex.I * ((-(Real.pi * a / Δ * E / a) : ℝ) : ℂ))
      + (1 / 2 : ℂ) * Complex.exp (Complex.I * ((-(Real.pi * a / Δ * (E + Δ) / a) : ℝ) : ℂ)) = 0 := by
  have e : (-(Real.pi * a / Δ * (E + Δ) / a) : ℝ) = -(Real.pi * a / Δ * E / a) - Real.pi := by
    field_simp
    ring
  rw [e]
  push_cast
  rw [mul_sub, Complex.exp_sub, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  ring

/-- IV.08.T07 (2), the step "replacing each level by a band of half-width `δ` about it changes the return
amplitude for `|t| ≤ T` by at most `T δ / a` and its squared modulus by at most `2 T δ / a`": for levels
`E_i` with weights `p_i ≥ 0` of sum one, and each level replaced by a distribution `ν_i` of total weight
one carried within `δ` of the level. -/
theorem band_return_amplitude_close {ι : Type*} (s : Finset ι) (p E : ι → ℝ) (ν : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ν i)] (δ a t T : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1)
    (hsupp : ∀ i ∈ s, ∀ᵐ x ∂ν i, |x - E i| ≤ δ) (hδ : 0 ≤ δ) (ht : |t| ≤ T) :
    ‖∑ i ∈ s, (p i : ℂ) * ∫ x, Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ)) ∂ν i
        - ∑ i ∈ s, (p i : ℂ) * Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ))‖ ≤ T * δ / |a|
      ∧ |‖∑ i ∈ s, (p i : ℂ) * ∫ x, Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ)) ∂ν i‖ ^ 2
          - ‖∑ i ∈ s, (p i : ℂ) * Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ))‖ ^ 2|
        ≤ 2 * (T * δ / |a|) := by
  have hunit : ∀ y : ℝ, ‖Complex.exp (Complex.I * (y : ℂ))‖ = 1 := fun y => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I y
  have hcont : Continuous fun x : ℝ => Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ)) := by
    fun_prop
  have hint : ∀ i, Integrable (fun x : ℝ => Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ))) (ν i) :=
    fun i => Integrable.of_bound hcont.aestronglyMeasurable 1
      (Eventually.of_forall fun x => (hunit _).le)
  have hC : 0 ≤ |t| * δ / |a| := by positivity
  have hCT : |t| * δ / |a| ≤ T * δ / |a| := by gcongr
  have hone : ∀ i ∈ s, ‖∫ x, Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ)) ∂ν i
      - Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ))‖ ≤ |t| * δ / |a| := by
    intro i hi
    have e : ∫ x, Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ)) ∂ν i
        - Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ))
        = ∫ x, (Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ))
          - Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ))) ∂ν i := by
      rw [integral_sub (hint i) (integrable_const _), integral_const]
      simp
    rw [e]
    have hb := norm_integral_le_of_norm_le_const (μ := ν i)
      (f := fun x : ℝ => Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ))
          - Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ))) (C := |t| * δ / |a|) (by
        filter_upwards [hsupp i hi] with x hx
        refine (AbstractPhysics.Unification.FurtherStatements.phase_change_le t x (E i) a).trans ?_
        gcongr)
    simpa using hb
  have hdiff : ‖∑ i ∈ s, (p i : ℂ) * ∫ x, Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ)) ∂ν i
        - ∑ i ∈ s, (p i : ℂ) * Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ))‖
      ≤ |t| * δ / |a| := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ i ∈ s, ((p i : ℂ) * ∫ x, Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ)) ∂ν i
            - (p i : ℂ) * Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ)))‖
        ≤ ∑ i ∈ s, p i * (|t| * δ / |a|) := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp i hi)]
          exact mul_le_mul_of_nonneg_left (hone i hi) (hp i hi)
      _ = |t| * δ / |a| := by rw [← Finset.sum_mul, hsum, one_mul]
  have hA : ‖∑ i ∈ s, (p i : ℂ) * ∫ x, Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ)) ∂ν i‖ ≤ 1 := by
    calc _ ≤ ∑ i ∈ s, p i * 1 := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp i hi)]
          refine mul_le_mul_of_nonneg_left ?_ (hp i hi)
          have hb := norm_integral_le_of_norm_le_const (μ := ν i)
            (f := fun x : ℝ => Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ))) (C := 1)
            (Eventually.of_forall fun x => (hunit _).le)
          simpa using hb
      _ = 1 := by rw [← Finset.sum_mul, hsum, one_mul]
  have hB : ‖∑ i ∈ s, (p i : ℂ) * Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ))‖ ≤ 1 := by
    calc _ ≤ ∑ i ∈ s, p i * 1 := by
          refine norm_sum_le_of_le _ fun i hi => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp i hi), hunit]
      _ = 1 := by rw [← Finset.sum_mul, hsum, one_mul]
  refine ⟨hdiff.trans hCT, ?_⟩
  set A := ∑ i ∈ s, (p i : ℂ) * ∫ x, Complex.exp (Complex.I * ((-(t * x / a) : ℝ) : ℂ)) ∂ν i
  set B := ∑ i ∈ s, (p i : ℂ) * Complex.exp (Complex.I * ((-(t * E i / a) : ℝ) : ℂ))
  have h1 : |‖A‖ - ‖B‖| ≤ ‖A - B‖ := abs_norm_sub_norm_le A B
  have h2 : ‖A‖ ^ 2 - ‖B‖ ^ 2 = (‖A‖ - ‖B‖) * (‖A‖ + ‖B‖) := by ring
  rw [h2, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg A) (norm_nonneg B))]
  have h3 : |‖A‖ - ‖B‖| ≤ T * δ / |a| := h1.trans (hdiff.trans hCT)
  nlinarith [abs_nonneg (‖A‖ - ‖B‖), norm_nonneg A, norm_nonneg B]

/-- IV.08.T07 (2), the step "the amplitude of bands with densities tends to zero": for a density `ρ` of
the spectral weight and `a ≠ 0`, the return amplitude `∫ e^{-itE/a} ρ(E) dE` tends to nought as `|t|`
grows without bound. -/
theorem band_return_amplitude_tends_to_zero (ρ : ℝ → ℂ) (a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun t : ℝ => ∫ E : ℝ, Complex.exp (Complex.I * ((-(t * E / a) : ℝ) : ℂ)) * ρ E)
      (cocompact ℝ) (𝓝 0) := by
  have hc : (2 * Real.pi * a)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hg : Tendsto (fun t : ℝ => t * (2 * Real.pi * a)⁻¹) (cocompact ℝ) (cocompact ℝ) :=
    (Homeomorph.mulRight₀ _ hc).isClosedEmbedding.tendsto_cocompact
  have h := (Real.tendsto_integral_exp_smul_cocompact ρ).comp hg
  refine h.congr fun t => ?_
  simp only [Function.comp_apply]
  congr 1
  funext E
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2
  rw [mul_comm Complex.I]
  congr 2
  field_simp

/-- IV.08.T07 (3), the step "for a bounded energy on a space of infinite dimension, such as
`H e_k = w_k e_k` with bounded `w_k`, infinitely many states lie in one window": for a bounded sequence of
levels and every width `ε > 0` there is a window of that half-width that holds infinitely many of the
levels. -/
theorem bounded_levels_infinite_in_window (w : ℕ → ℝ) (B : ℝ) (hB : ∀ k, |w k| ≤ B) (ε : ℝ)
    (hε : 0 < ε) : ∃ c : ℝ, {k : ℕ | |w k - c| < ε}.Infinite := by
  obtain ⟨c, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (-B) B)
    (x := w) (fun k => abs_le.1 (hB k))
  refine ⟨c, ?_⟩
  have hev : ∀ᶠ n in atTop, |w (φ n) - c| < ε := by
    have := hlim.eventually (Metric.ball_mem_nhds c hε)
    filter_upwards [this] with n hn
    simpa [Real.dist_eq] using hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => φ (n + N)) ?_ ?_
  · intro m n h
    have := hφ.injective h
    omega
  · intro n
    exact hN (n + N) (by omega)

end FiniteObservation

/-! ## Time averages on a cycle: every start returns, and one cycle (IV.04.T04) -/

section OneCycle

variable {α : Type*} [Fintype α]

/-- IV.04.T04, the step "every start returns": under an invertible map of finitely many places every
place is periodic, and the least period runs once through the cycle: the places `f^[i] x` for `i` below
the least period are distinct. -/
theorem every_start_returns (f : α → α) (hf : Function.Bijective f) (x : α) :
    0 < Function.minimalPeriod f x ∧ f^[Function.minimalPeriod f x] x = x
      ∧ Set.InjOn (fun i : ℕ => f^[i] x) (Set.Iio (Function.minimalPeriod f x)) := by
  have hper : x ∈ Function.periodicPts f := by
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] x)
    wlog hlt : i < j generalizing i j
    · exact this j i hij.symm h.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    have e : f^[i] (f^[j - i] x) = f^[i] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]; exact h.symm
    exact Function.mk_mem_periodicPts (Nat.sub_pos_of_lt hlt) (hf.1.iterate i e)
  exact ⟨Function.minimalPeriod_pos_of_mem_periodicPts hper,
    Function.isPeriodicPt_minimalPeriod f x, Function.iterate_injOn_Iio_minimalPeriod⟩

/-- IV.04.T04, the last sentence: for an invertible map of finitely many places, the average of every
reading over a whole period from every start is its mean over all places exactly when the map has one
cycle, that is, when every place is reached from every place. -/
theorem cycle_mean_all_places_iff (f : α → α) (hf : Function.Bijective f) :
    (∀ (g : α → ℝ) (x : α),
        (∑ i ∈ Finset.range (Function.minimalPeriod f x), g (f^[i] x)) / Function.minimalPeriod f x
          = (∑ y, g y) / Fintype.card α)
      ↔ ∀ x y : α, ∃ i : ℕ, f^[i] x = y := by
  classical
  constructor
  · intro h x y
    by_contra hne
    push Not at hne
    have := h (fun z => if z = y then 1 else 0) x
    rw [Finset.sum_eq_zero (fun i _ => by simp [hne i]), zero_div] at this
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    have hcard : (0 : ℝ) < Fintype.card α := by
      exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩
    have : (0 : ℝ) < 1 / Fintype.card α := by positivity
    linarith
  · intro h g x
    obtain ⟨hpos, -, hinj⟩ := every_start_returns f hf x
    set p := Function.minimalPeriod f x with hp
    have himg : (Finset.range p).image (fun i : ℕ => f^[i] x) = Finset.univ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, iff_true]
      obtain ⟨i, hi⟩ := h x y
      exact ⟨i % p, Nat.mod_lt _ hpos, by rw [hp, Function.iterate_mod_minimalPeriod_eq, hi]⟩
    have hinj' : Set.InjOn (fun i : ℕ => f^[i] x) (Finset.range p : Set ℕ) := by
      intro i hi j hj hij
      exact hinj (by simpa using hi) (by simpa using hj) hij
    have hsum : ∑ y, g y = ∑ i ∈ Finset.range p, g (f^[i] x) := by
      rw [← himg, Finset.sum_image hinj']
    have hcard : Fintype.card α = p := by
      rw [← Finset.card_univ, ← himg, Finset.card_image_of_injOn hinj', Finset.card_range]
    rw [hsum, hcard]

end OneCycle

/-! ## The geometric reading as a norm (IV.08.T06) -/

section StepNorm

open Matrix AbstractPhysics.AbstractStructure.Action

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace of a self-adjoint projection is its rank. -/
theorem projection_trace_eq_rank (P : Matrix n n ℂ) (hH : P.IsHermitian) (hP : P * P = P) :
    P.trace = (P.rank : ℂ) := by
  have h01 : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    have h1 := hH.mulVec_eigenvectorBasis i
    have h2 : (P * P).mulVec (hH.eigenvectorBasis i).ofLp
        = (hH.eigenvalues i * hH.eigenvalues i) • (hH.eigenvectorBasis i).ofLp := by
      rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h1, smul_smul]
    rw [hP, h1] at h2
    have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have := hH.eigenvectorBasis.orthonormal.ne_zero i
      exact this (by ext j; simpa using congrFun h0 j)
    have h3 : (hH.eigenvalues i - hH.eigenvalues i * hH.eigenvalues i) • (hH.eigenvectorBasis i).ofLp
        = 0 := by rw [sub_smul, ← h2, sub_self]
    rcases smul_eq_zero.1 h3 with h4 | h4
    · have : hH.eigenvalues i * (1 - hH.eigenvalues i) = 0 := by linarith
      rcases mul_eq_zero.1 this with h5 | h5
      · exact Or.inl h5
      · exact Or.inr (by linarith)
    · exact absurd h4 hne
  rw [hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases h01 i with h | h <;> simp [h]

/-- IV.08.T06, the step "the squared norm of the step is the displayed sum": for a scale action
`F(r) = ∑ r^k P_k` with self-adjoint projections that annihilate one another, the sum of the squared
moduli of the entries of `F(e^δ) - F(1)` is `∑ d_k (e^{kδ} - 1)²` with `d_k` the rank of `P_k`. -/
theorem step_norm_identity (s : Finset ℤ) (P : ℤ → Matrix n n ℂ) (hH : ∀ k ∈ s, (P k).IsHermitian)
    (hP : ∀ i ∈ s, ∀ j ∈ s, P i * P j = if i = j then P i else 0) (δ : ℝ) :
    ∑ i, ∑ j, ‖(scaleFamily s P (Real.exp δ : ℂ) - scaleFamily s P 1) i j‖ ^ 2
      = ∑ k ∈ s, ((P k).rank : ℝ) * (Real.exp (k * δ) - 1) ^ 2 := by
  set c : ℤ → ℝ := fun k => Real.exp (k * δ) - 1 with hc
  set M : Matrix n n ℂ := scaleFamily s P (Real.exp δ : ℂ) - scaleFamily s P 1 with hM
  have hMsum : M = ∑ k ∈ s, (c k : ℂ) • P k := by
    rw [hM]
    unfold scaleFamily
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [_root_.one_zpow, ← sub_smul]
    congr 1
    have hz : Real.exp (k * δ) = Real.exp δ ^ k := by
      rw [mul_comm, Real.exp_mul, Real.rpow_intCast]
    simp only [hc]
    rw [hz]
    push_cast
    rfl
  have hMH : Mᴴ = M := by
    rw [hMsum, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Matrix.conjTranspose_smul, (hH k hk).eq]
    simp
  have hMM : Mᴴ * M = ∑ k ∈ s, ((c k : ℂ) ^ 2) • P k := by
    rw [hMH, hMsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [Matrix.smul_mul, Matrix.mul_smul, hP i hi i hi, smul_smul, pow_two]
      simp
    · intro j hj hne
      rw [Matrix.smul_mul, Matrix.mul_smul, hP i hi j hj]
      simp [Ne.symm hne]
    · intro h'
      exact absurd hi h'
  have htr : (Mᴴ * M).trace = ((∑ i, ∑ j, ‖M i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace, Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hfin : ((∑ i, ∑ j, ‖M i j‖ ^ 2 : ℝ) : ℂ)
      = ((∑ k ∈ s, ((P k).rank : ℝ) * c k ^ 2 : ℝ) : ℂ) := by
    rw [← htr, hMM, Matrix.trace_sum]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkk : P k * P k = P k := by simpa using hP k hk k hk
    rw [Matrix.trace_smul, projection_trace_eq_rank (P k) (hH k hk) hkk, smul_eq_mul]
    ring
  exact_mod_cast hfin

end StepNorm

/-! ## The eigenvalues of a state as classical weights, in any dimension (IV.09.T03 (7), IV.03.X01) -/

section EigenvalueWeightsHilbert

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- IV.09.T03 (7), the identity without a restriction on the dimension, for each vector of an orthonormal
eigenbasis `e_i` of the state (a Hilbert basis): for a bounded self-adjoint `Q`,
`⟨e_i, Q² e_i⟩ - ⟨e_i, Q e_i⟩² = ∑_{j ≠ i} |Q_{ji}|²`. Weighted with the eigenvalues `p_i` of the state
and summed over `i`, the left side is `Tr (ρ Q²) - ∑ p_i Q_ii²`. -/
theorem eigenvalue_weights_identity_hilbert [DecidableEq ι] (b : HilbertBasis ι ℂ H) (Q : H →L[ℂ] H)
    (hQ : IsSelfAdjoint Q) (i : ι) :
    HasSum (fun j : ι => if j = i then 0 else ‖inner ℂ (b j) (Q (b i))‖ ^ 2)
      ((inner ℂ (b i) (Q (Q (b i)))).re - (inner ℂ (b i) (Q (b i))).re ^ 2) := by
  have hsym : ∀ x y : H, inner ℂ (Q x) y = inner ℂ x (Q y) := fun x y => by
    have := ContinuousLinearMap.adjoint_inner_left Q y x
    rw [hQ.adjoint_eq] at this
    exact this
  have hpars := b.hasSum_inner_mul_inner (Q (b i)) (Q (b i))
  have hterm : ∀ j, inner ℂ (Q (b i)) (b j) * inner ℂ (b j) (Q (b i))
      = ((‖inner ℂ (b j) (Q (b i))‖ ^ 2 : ℝ) : ℂ) := by
    intro j
    rw [← inner_conj_symm (Q (b i)) (b j), Complex.conj_mul', Complex.ofReal_pow]
  have hre : HasSum (fun j : ι => ‖inner ℂ (b j) (Q (b i))‖ ^ 2)
      (inner ℂ (Q (b i)) (Q (b i))).re := by
    have h := (Complex.hasSum_re hpars)
    refine h.congr_fun fun j => ?_
    rw [hterm j, Complex.ofReal_re]
  have hup := hre.update i 0
  have hreal : (inner ℂ (b i) (Q (b i))).im = 0 := by
    have h := inner_conj_symm (𝕜 := ℂ) (b i) (Q (b i))
    rw [hsym] at h
    have := congrArg Complex.im h
    simp only [Complex.conj_im] at this
    linarith
  have hnorm : ‖inner ℂ (b i) (Q (b i))‖ ^ 2 = (inner ℂ (b i) (Q (b i))).re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hreal]; ring
  have hval : (0 : ℝ) - ‖inner ℂ (b i) (Q (b i))‖ ^ 2 + (inner ℂ (Q (b i)) (Q (b i))).re
      = (inner ℂ (b i) (Q (Q (b i)))).re - (inner ℂ (b i) (Q (b i))).re ^ 2 := by
    rw [hnorm, hsym]; ring
  rw [hval] at hup
  refine hup.congr_fun fun j => ?_
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- IV.09.T03 (7), the case of equality without a restriction on the dimension: for each vector of the
eigenbasis of the state the difference `⟨e_i, Q² e_i⟩ - ⟨e_i, Q e_i⟩²` is not negative, and it is zero for
every `i` exactly when `Q` is diagonal in that eigenbasis. -/
theorem eigenvalue_weights_zero_iff_hilbert (b : HilbertBasis ι ℂ H) (Q : H →L[ℂ] H)
    (hQ : IsSelfAdjoint Q) :
    (∀ i, 0 ≤ (inner ℂ (b i) (Q (Q (b i)))).re - (inner ℂ (b i) (Q (b i))).re ^ 2)
      ∧ ((∀ i, (inner ℂ (b i) (Q (Q (b i)))).re - (inner ℂ (b i) (Q (b i))).re ^ 2 = 0)
        ↔ ∀ i j, j ≠ i → inner ℂ (b j) (Q (b i)) = 0) := by
  classical
  have hnn : ∀ i j : ι, 0 ≤ (if j = i then (0 : ℝ) else ‖inner ℂ (b j) (Q (b i))‖ ^ 2) := by
    intro i j; split_ifs <;> positivity
  refine ⟨fun i => (eigenvalue_weights_identity_hilbert b Q hQ i).nonneg (hnn i), ?_⟩
  constructor
  · intro h i j hji
    have hs := eigenvalue_weights_identity_hilbert b Q hQ i
    rw [h i, hasSum_zero_iff_of_nonneg (hnn i)] at hs
    have := congrFun hs j
    simpa [hji] using this
  · intro h i
    have hs := eigenvalue_weights_identity_hilbert b Q hQ i
    have hz : (fun j : ι => if j = i then (0 : ℝ) else ‖inner ℂ (b j) (Q (b i))‖ ^ 2) = 0 := by
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj, h i j hj]
    rw [hz] at hs
    exact hs.unique hasSum_zero

end EigenvalueWeightsHilbert

/-! ## The constant of a body in a background (IV.06.P01 (2)) -/

/-- IV.06.P01 (2), the constant `N c_*` of a body: with the energy `N √(c² κ² + Ω²)` in a background of
clock rate `N`, the rate of place in the reference time, `N c² κ / √(c² κ² + Ω²)`, tends to `N c` at large
wave numbers. -/
theorem body_constant_in_background (N c Ω : ℝ) (hc : 0 < c) (hΩ : 0 < Ω) :
    Tendsto (fun κ : ℝ => N * (c ^ 2 * κ / Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2))) atTop (𝓝 (N * c)) :=
  (sqrt_branch_rate_tends_to_bound c Ω hc hΩ).const_mul N

/-! ## The statistical state and the Gibbs state (IV.04.D01) -/

section GibbsComparison

open Matrix

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

omit [DecidableEq n] in
/-- IV.04.D01, the step "it is the Gibbs state only for weights `w_E ∝ d_E e^{-β E}`": for pairwise
orthogonal sectors `P_E` of non-zero trace `d_E`, the statistical state `∑ (w_E / d_E) P_E` of a
preparation is the Gibbs state `∑ (e^{-β E} / Z) P_E`, `Z = ∑ d_E e^{-β E}`, exactly when
`w_E = d_E e^{-β E} / Z` for every `E`. -/
theorem statState_eq_gibbs_iff (P : ι → Matrix n n ℂ)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (hd : ∀ i, (P i).trace ≠ 0)
    (ρ : Matrix n n ℂ) (E : ι → ℝ) (β : ℝ) :
    PhaseOne.statState P ρ
        = ∑ i, ((Real.exp (-(β * E i)) : ℂ) / ∑ j, (P j).trace * (Real.exp (-(β * E j)) : ℂ)) • P i
      ↔ ∀ i, (ρ * P i).trace
          = (P i).trace * (Real.exp (-(β * E i)) : ℂ) / ∑ j, (P j).trace * (Real.exp (-(β * E j)) : ℂ) := by
  have hne : ∀ i, P i ≠ 0 := fun i h0 => hd i (by rw [h0, Matrix.trace_zero])
  have key : ∀ a b : ι → ℂ, (∑ i, a i • P i = ∑ i, b i • P i) ↔ ∀ i, a i = b i := by
    intro a b
    constructor
    · intro h j
      have h' := congrArg (fun M => M * P j) h
      simp only [Finset.sum_mul, Matrix.smul_mul, hP] at h'
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
      have h2 : (a j - b j) • P j = 0 := by rw [sub_smul, h', sub_self]
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact sub_eq_zero.1 h3
      · exact absurd h3 (hne j)
    · intro h
      exact Finset.sum_congr rfl fun i _ => by rw [h i]
  unfold PhaseOne.statState
  rw [key]
  refine forall_congr' fun i => ?_
  rw [div_eq_iff (hd i)]
  constructor
  · intro h; rw [h]; ring
  · intro h; rw [h]; ring

end GibbsComparison

/-! ## A common eigenvector, and no finite span kept by the free evolution (IV.09.T03 (2)) -/

section CommonEigenvector

/-- IV.09.T03 (2), the step "a subspace of finite dimension invariant under a unitary group contains a
common eigenvector": a non-zero subspace of finite dimension of a complex vector space that is invariant
under a family of linear maps that commute with one another contains a common eigenvector of the family. -/
theorem exists_common_eigenvector {V ι : Type*} [AddCommGroup V] [Module ℂ V] (T : ι → V →ₗ[ℂ] V)
    (hcomm : ∀ i j (v : V), T i (T j v) = T j (T i v)) (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (hW : W ≠ ⊥) (hinv : ∀ i, ∀ w ∈ W, T i w ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, T i v = c • v := by
  suffices H : ∀ (m : ℕ) (W : Submodule ℂ V) [FiniteDimensional ℂ W], Module.finrank ℂ W ≤ m → W ≠ ⊥ →
      (∀ i, ∀ w ∈ W, T i w ∈ W) → ∃ v ∈ W, v ≠ 0 ∧ ∀ i, ∃ c : ℂ, T i v = c • v from
    H _ W le_rfl hW hinv
  intro m
  induction m with
  | zero =>
    intro W _ hfin hW _
    exact absurd (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 hfin)) hW
  | succ m ih =>
    intro W _ hfin hW hinv
    by_cases hscal : ∀ i, ∃ c : ℂ, ∀ w ∈ W, T i w = c • w
    · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hW
      exact ⟨v, hv, hv0, fun i => (hscal i).imp fun c hc => hc v hv⟩
    · push Not at hscal
      obtain ⟨i, hi⟩ := hscal
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((T i).restrict (hinv i))
      obtain ⟨w, hw⟩ := hμ.exists_hasEigenvector
      set W' : Submodule ℂ V := W ⊓ LinearMap.ker (T i - μ • (1 : V →ₗ[ℂ] V)) with hW'
      have hmem : ∀ v, v ∈ W' ↔ v ∈ W ∧ T i v = μ • v := by
        intro v
        rw [hW', Submodule.mem_inf, LinearMap.mem_ker]
        simp [sub_eq_zero]
      have hle : W' ≤ W := inf_le_left
      have hlt : W' < W := by
        refine lt_of_le_of_ne hle fun heq => ?_
        obtain ⟨v, hv, hne⟩ := hi μ
        exact hne (((hmem v).1 (heq ▸ hv)).2)
      have : FiniteDimensional ℂ W' := Submodule.finiteDimensional_of_le hle
      have hfin' : Module.finrank ℂ W' ≤ m := by
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
      have hne' : W' ≠ ⊥ := by
        refine (Submodule.ne_bot_iff W').2 ⟨(w : V), (hmem _).2 ⟨w.2, ?_⟩, ?_⟩
        · have := congrArg Subtype.val hw.apply_eq_smul
          simpa using this
        · exact fun h0 => hw.2 (Subtype.ext h0)
      have hinv' : ∀ j, ∀ v ∈ W', T j v ∈ W' := by
        intro j v hv
        obtain ⟨hv1, hv2⟩ := (hmem v).1 hv
        exact (hmem _).2 ⟨hinv j v hv1, by rw [hcomm, hv2, map_smul]⟩
      obtain ⟨v, hv, hv0, hc⟩ := ih W' hfin' hne' hinv'
      exact ⟨v, hle hv, hv0, hc⟩

/-- IV.09.T03 (2), the step "hence no span of finitely many modes is invariant", in the Fourier variable:
for `κ ≠ 0`, `s > 0` and `ω(k) = ε + κ |k|^{2s}` on the whole space of dimension `d + 1`, a subspace of
finite dimension of the classes of measurable amplitudes that is invariant under the free evolution
`e^{i t ω(k)}` at every time is zero. -/
theorem no_finite_span_kept_by_free_evolution (d : ℕ) (ε κ s : ℝ) (hκ : κ ≠ 0) (hs : 0 < s)
    (m : ℝ → (EuclideanSpace ℝ (Fin (d + 1)) →ₘ[volume] ℂ))
    (hm : ∀ t : ℝ, (m t : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) =ᵐ[volume]
      fun k => Complex.exp (t * ((ε + κ * ‖k‖ ^ (2 * s) : ℝ) : ℂ) * Complex.I))
    (W : Submodule ℂ (EuclideanSpace ℝ (Fin (d + 1)) →ₘ[volume] ℂ)) [FiniteDimensional ℂ W]
    (hinv : ∀ t : ℝ, ∀ f ∈ W, m t * f ∈ W) : W = ⊥ := by
  by_contra hW
  let T : ℝ → (EuclideanSpace ℝ (Fin (d + 1)) →ₘ[volume] ℂ)
      →ₗ[ℂ] (EuclideanSpace ℝ (Fin (d + 1)) →ₘ[volume] ℂ) := fun t =>
    { toFun := fun f => m t * f
      map_add' := fun f g => by
        refine AEEqFun.ext ?_
        filter_upwards [AEEqFun.coeFn_mul (m t) (f + g), AEEqFun.coeFn_add f g,
          AEEqFun.coeFn_add (m t * f) (m t * g), AEEqFun.coeFn_mul (m t) f,
          AEEqFun.coeFn_mul (m t) g] with k h1 h2 h3 h4 h5
        rw [h1, h3]
        simp only [Pi.mul_apply, Pi.add_apply, h2, h4, h5, mul_add]
      map_smul' := fun c f => by
        refine AEEqFun.ext ?_
        filter_upwards [AEEqFun.coeFn_mul (m t) (c • f), AEEqFun.coeFn_smul c f,
          AEEqFun.coeFn_smul c (m t * f), AEEqFun.coeFn_mul (m t) f] with k h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3]
        simp only [Pi.mul_apply, Pi.smul_apply, h2, h4, smul_eq_mul]
        ring }
  obtain ⟨f, -, hf0, hc⟩ := exists_common_eigenvector T
    (fun t u f => by show m t * (m u * f) = m u * (m t * f); exact mul_left_comm _ _ _) W hW hinv
  refine hf0 (AEEqFun.ext ?_)
  have hz := PhaseOne.CoverageCorrespondences.no_mode_kept_by_free_evolution d ε κ s hκ hs
    (f : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (fun t => by
      obtain ⟨c, hct⟩ := hc t
      refine ⟨c, ?_⟩
      have h1 : m t * f = c • f := hct
      have h2 := AEEqFun.coeFn_mul (m t) f
      have h3 := AEEqFun.coeFn_smul c f
      rw [h1] at h2
      filter_upwards [h2, h3, hm t] with k hk2 hk3 hk
      rw [← hk]
      have := hk2.symm.trans hk3
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this)
  exact hz.trans AEEqFun.coeFn_zero.symm

end CommonEigenvector

/-! ## The exact class of readings, and equality as states (IV.04.T01 (3), (4)) -/

section ExactClass

open Matrix

open scoped ComplexOrder

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

/-- IV.04.T01 (4), the first sentence, both directions: for pairwise orthogonal sectors of non-zero
trace, the limit of the time average equals the statistical state exactly when every block `P_E ρ P_E`
is a multiple of `P_E`. -/
theorem dephase_eq_statState_iff (P : ι → Matrix n n ℂ)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (hd : ∀ i, (P i).trace ≠ 0)
    (ρ : Matrix n n ℂ) :
    PhaseOne.dephase P ρ = PhaseOne.statState P ρ ↔ ∀ i, ∃ c : ℂ, P i * ρ * P i = c • P i := by
  constructor
  · intro h i
    refine ⟨(ρ * P i).trace / (P i).trace, ?_⟩
    have h1 : P i * PhaseOne.dephase P ρ * P i = P i * ρ * P i := by
      unfold PhaseOne.dephase
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
      · have e : P i * (P i * ρ * P i) * P i = (P i * P i) * ρ * (P i * P i) := by
          simp only [Matrix.mul_assoc]
        rw [e, hP i i]; simp
      · intro j _ hji
        have e : P i * (P j * ρ * P j) * P i = (P i * P j) * ρ * (P j * P i) := by
          simp only [Matrix.mul_assoc]
        rw [e, hP i j]; simp [Ne.symm hji]
      · simp
    have h2 : P i * PhaseOne.statState P ρ * P i = ((ρ * P i).trace / (P i).trace) • P i := by
      unfold PhaseOne.statState
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
      · rw [Matrix.mul_smul, Matrix.smul_mul, hP i i]; simp [hP i i]
      · intro j _ hji
        rw [Matrix.mul_smul, Matrix.smul_mul, hP i j]; simp [Ne.symm hji]
      · simp
    rw [← h1, h, h2]
  · intro h
    choose c hc using h
    exact PhaseOne.dephase_eq_statState_of_scalar_blocks P ρ c hP hd hc

omit [Fintype ι] [DecidableEq ι] in
/-- A self-adjoint matrix whose mean in every state (positive semidefinite, of trace one) is zero is
zero. -/
theorem hermitian_zero_of_state_means (B : Matrix n n ℂ) (hBH : B.IsHermitian)
    (h : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 → (ρ * B).trace = 0) : B = 0 := by
  refine hBH.eigenvalues_eq_zero_iff.1 ?_
  funext k
  set v : n → ℂ := ⇑(hBH.eigenvectorBasis k) with hv
  have hnorm : v ⬝ᵥ star v = 1 := by
    have h1 := hBH.eigenvectorBasis.orthonormal.1 k
    have h2 : inner ℂ (hBH.eigenvectorBasis k) (hBH.eigenvectorBasis k) = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, h1]; simp
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
    exact h2
  have hzero := h (vecMulVec v (star v)) (Matrix.posSemidef_vecMulVec_self_star v)
    (by rw [Matrix.trace_vecMulVec]; exact hnorm)
  have h3 : (vecMulVec v (star v) * B).trace = star v ⬝ᵥ (B *ᵥ v) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rw [hBH.eigenvalues_eq, ← hv, ← h3, hzero]
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- A matrix whose mean in every state (positive semidefinite, of trace one) is zero is zero. -/
theorem matrix_zero_of_state_means (B : Matrix n n ℂ)
    (h : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 → (ρ * B).trace = 0) : B = 0 := by
  have hadj : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 → (ρ * Bᴴ).trace = 0 := by
    intro ρ hρ h1
    have e : ρ * Bᴴ = (B * ρ)ᴴ := by rw [Matrix.conjTranspose_mul, hρ.isHermitian.eq]
    rw [e, Matrix.trace_conjTranspose, Matrix.trace_mul_comm, h ρ hρ h1, star_zero]
  have h1 : B + Bᴴ = 0 := by
    refine hermitian_zero_of_state_means _ ?_ fun ρ hρ ht => ?_
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
    · rw [Matrix.mul_add, Matrix.trace_add, h ρ hρ ht, hadj ρ hρ ht, add_zero]
  have h2 : Complex.I • (B - Bᴴ) = 0 := by
    refine hermitian_zero_of_state_means _ ?_ fun ρ hρ ht => ?_
    · unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
      simp only [Complex.star_def, Complex.conj_I, neg_smul]
      rw [← smul_neg, neg_sub]
    · rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, h ρ hρ ht,
        hadj ρ hρ ht, sub_self, smul_zero]
  have h3 : B - Bᴴ = 0 := by
    rcases smul_eq_zero.1 h2 with h4 | h4
    · exact absurd h4 Complex.I_ne_zero
    · exact h4
  have h4 : (2 : ℂ) • B = 0 := by
    have : (2 : ℂ) • B = (B + Bᴴ) + (B - Bᴴ) := by rw [two_smul]; abel
    rw [this, h1, h3, add_zero]
  rcases smul_eq_zero.1 h4 with h5 | h5
  · exact absurd h5 two_ne_zero
  · exact h5

/-- IV.04.T01 (3), both directions, and the necessity in IV.04.T03 (where the ordered product is not
self-adjoint in general): for pairwise orthogonal sectors of non-zero trace and any matrix `A`, the limit
of the time average and the statistical state give `A` the same mean for every preparation (every
positive semidefinite `ρ` of trace one) exactly when every compression `P_E A P_E` is a multiple of
`P_E`. -/
theorem agree_iff_scalar_compressions (P : ι → Matrix n n ℂ)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (hd : ∀ i, (P i).trace ≠ 0)
    (A : Matrix n n ℂ) :
    (∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 →
        (PhaseOne.dephase P ρ * A).trace = (PhaseOne.statState P ρ * A).trace)
      ↔ ∀ i, ∃ c : ℂ, P i * A * P i = c • P i := by
  constructor
  · intro h
    set c : ι → ℂ := fun i => (P i * A).trace / (P i).trace with hc
    set B : Matrix n n ℂ := ∑ i, P i * A * P i - ∑ i, c i • P i with hB
    have hA1 : ∀ ρ : Matrix n n ℂ,
        (PhaseOne.dephase P ρ * A).trace = (ρ * ∑ i, P i * A * P i).trace := by
      intro ρ
      unfold PhaseOne.dephase
      rw [Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e1 : P i * ρ * P i * A = P i * (ρ * P i * A) := by simp only [Matrix.mul_assoc]
      have e2 : ρ * (P i * A * P i) = (ρ * P i * A) * P i := by simp only [Matrix.mul_assoc]
      rw [e1, e2, Matrix.trace_mul_comm]
    have hA2 : ∀ ρ : Matrix n n ℂ,
        (PhaseOne.statState P ρ * A).trace = (ρ * ∑ i, c i • P i).trace := by
      intro ρ
      unfold PhaseOne.statState
      rw [Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul]
      simp only [hc]
      ring
    have htr : ∀ ρ : Matrix n n ℂ, (ρ * B).trace
        = (PhaseOne.dephase P ρ * A).trace - (PhaseOne.statState P ρ * A).trace := by
      intro ρ
      rw [hB, Matrix.mul_sub, Matrix.trace_sub, hA1, hA2]
    have hB0 : B = 0 := matrix_zero_of_state_means B fun ρ hρ h1 => by
      rw [htr, h ρ hρ h1, sub_self]
    intro j
    refine ⟨c j, ?_⟩
    have h1 : P j * (∑ i, P i * A * P i) * P j = P j * A * P j := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
      · have e : P j * (P j * A * P j) * P j = (P j * P j) * A * (P j * P j) := by
          simp only [Matrix.mul_assoc]
        rw [e, hP j j]; simp
      · intro i _ hij
        have e : P j * (P i * A * P i) * P j = (P j * P i) * A * (P i * P j) := by
          simp only [Matrix.mul_assoc]
        rw [e, hP j i]; simp [Ne.symm hij]
      · simp
    have h2 : P j * (∑ i, c i • P i) * P j = c j • P j := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
      · rw [Matrix.mul_smul, Matrix.smul_mul, hP j j]; simp [hP j j]
      · intro i _ hij
        rw [Matrix.mul_smul, Matrix.smul_mul, hP j i]; simp [Ne.symm hij]
      · simp
    have h3 : P j * B * P j = 0 := by rw [hB0]; simp
    rw [hB, Matrix.mul_sub, Matrix.sub_mul, h1, h2, sub_eq_zero] at h3
    exact h3
  · intro h ρ _ _
    choose c hc using h
    obtain ⟨h1, h2⟩ := PhaseOne.agree_on_scalar_compressions P ρ A c hP hd hc
    rw [h1, h2]

end ExactClass

/-! ## The two accounts of the mean force for any measure of momentum states (IV.05.T01, IV.05.T02) -/

section AnyStates

variable {Ω : Type*} [MeasurableSpace Ω]

/-- IV.05.T01 under its condition for infinitely many momentum states ("the sum `z` converges and may be
differentiated term by term"): for any measure of the momentum states, if `z(N) = ∫ e^{-β N ε}` is
positive and has the derivative in `N` obtained under the integral, then
`(1/β) ∂_N ln z = -⟨ε⟩`, the mean taken with the weights `e^{-β N ε} / z`. -/
theorem counted_force_any_states (μ : Measure Ω) (ε : Ω → ℝ) (β N : ℝ) (hβ : β ≠ 0)
    (hz : 0 < ∫ p, Real.exp (-(β * N * ε p)) ∂μ)
    (hterm : HasDerivAt (fun n : ℝ => ∫ p, Real.exp (-(β * n * ε p)) ∂μ)
      (∫ p, -(β * ε p) * Real.exp (-(β * N * ε p)) ∂μ) N) :
    HasDerivAt (fun n : ℝ => 1 / β * Real.log (∫ p, Real.exp (-(β * n * ε p)) ∂μ))
      (-((∫ p, ε p * Real.exp (-(β * N * ε p)) ∂μ) / ∫ p, Real.exp (-(β * N * ε p)) ∂μ)) N := by
  have e : ∫ p, -(β * ε p) * Real.exp (-(β * N * ε p)) ∂μ
      = -β * ∫ p, ε p * Real.exp (-(β * N * ε p)) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun p => by ring)
  have h := (hterm.log hz.ne').const_mul (1 / β)
  refine h.congr_deriv ?_
  rw [e]
  generalize (∫ p, ε p * Real.exp (-(β * N * ε p)) ∂μ) = I1
  generalize (∫ p, Real.exp (-(β * N * ε p)) ∂μ) = z
  field_simp

/-- IV.05.T02, the step `∂_N U = ⟨ε⟩ - β N Var(ε)` of the proof, for any measure of the momentum states
under the same condition: if the sums `∫ e^{-β N ε}` and `∫ ε e^{-β N ε}` have the derivatives in `N`
obtained under the integral, the mean energy `U = N ⟨ε⟩` has this rate in `N`. -/
theorem mean_energy_rate_any_states (μ : Measure Ω) (ε : Ω → ℝ) (β N : ℝ)
    (hz : (∫ p, Real.exp (-(β * N * ε p)) ∂μ) ≠ 0)
    (h0 : HasDerivAt (fun n : ℝ => ∫ p, Real.exp (-(β * n * ε p)) ∂μ)
      (-β * ∫ p, ε p * Real.exp (-(β * N * ε p)) ∂μ) N)
    (h1 : HasDerivAt (fun n : ℝ => ∫ p, ε p * Real.exp (-(β * n * ε p)) ∂μ)
      (-β * ∫ p, ε p ^ 2 * Real.exp (-(β * N * ε p)) ∂μ) N) :
    HasDerivAt (fun n : ℝ => n * ((∫ p, ε p * Real.exp (-(β * n * ε p)) ∂μ)
        / ∫ p, Real.exp (-(β * n * ε p)) ∂μ))
      ((∫ p, ε p * Real.exp (-(β * N * ε p)) ∂μ) / (∫ p, Real.exp (-(β * N * ε p)) ∂μ)
        - β * N * ((∫ p, ε p ^ 2 * Real.exp (-(β * N * ε p)) ∂μ) / (∫ p, Real.exp (-(β * N * ε p)) ∂μ)
          - ((∫ p, ε p * Real.exp (-(β * N * ε p)) ∂μ)
            / (∫ p, Real.exp (-(β * N * ε p)) ∂μ)) ^ 2)) N := by
  have h := (hasDerivAt_id N).mul (h1.div h0 hz)
  refine h.congr_deriv ?_
  simp only [id, Pi.div_apply]
  generalize (∫ p, ε p ^ 2 * Real.exp (-(β * N * ε p)) ∂μ) = M2
  generalize (∫ p, ε p * Real.exp (-(β * N * ε p)) ∂μ) = M1
  generalize hM0 : (∫ p, Real.exp (-(β * N * ε p)) ∂μ) = M0 at hz ⊢
  field_simp
  ring

end AnyStates

/-! ## The Gaussian aggregation (IV.07.C01) -/

section GaussianAggregation

open AbstractPhysics.Unification.ScaleAndRenormalization

/-- IV.07.C01, the Gaussian integral of the proof: for a standard Gaussian variable `Z`, `k > 0` and
`v ≥ 0`, `E e^{-k (u + √v Z)² / 2} = (1 + k v)^{-1/2} e^{-k u² / (2 (1 + k v))}`. -/
theorem gaussian_aggregation (k u v : ℝ) (hk : 0 < k) (hv : 0 ≤ v) :
    ∫ z : ℝ, Real.exp (-(k * (u + Real.sqrt v * z) ^ 2 / 2))
        * (Real.exp (-(z ^ 2 / 2)) / Real.sqrt (2 * Real.pi))
      = (1 + k * v) ^ (-(1 / 2 : ℝ)) * Real.exp (-(k * u ^ 2 / (2 * (1 + k * v)))) := by
  have hq : 0 < 1 + k * v := by positivity
  have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv
  set b : ℂ := ((-((1 + k * v) / 2) : ℝ) : ℂ) with hb
  set c : ℂ := ((-(k * u * Real.sqrt v) : ℝ) : ℂ) with hc
  set d : ℂ := ((-(k * u ^ 2 / 2) : ℝ) : ℂ) with hd
  have hbre : b.re < 0 := by rw [hb, Complex.ofReal_re]; linarith
  have hC : ((∫ z : ℝ, Real.exp (-(k * (u + Real.sqrt v * z) ^ 2 / 2))
        * (Real.exp (-(z ^ 2 / 2)) / Real.sqrt (2 * Real.pi)) : ℝ) : ℂ)
      = (∫ z : ℝ, Complex.exp (b * (z : ℂ) ^ 2 + c * z + d)) * ((1 / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) := by
    rw [← integral_mul_const]
    refine (integral_ofReal (𝕜 := ℂ)).symm.trans ?_
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [hb, hc, hd]
    have e : (((-((1 + k * v) / 2) : ℝ) : ℂ) * (z : ℂ) ^ 2 + ((-(k * u * Real.sqrt v) : ℝ) : ℂ) * z
        + ((-(k * u ^ 2 / 2) : ℝ) : ℂ))
        = ((-(k * (u + Real.sqrt v * z) ^ 2 / 2) + -(z ^ 2 / 2) : ℝ) : ℂ) := by
      push_cast
      have hsv' : ((Real.sqrt v : ℝ) : ℂ) ^ 2 = (v : ℂ) := by exact_mod_cast hsv
      linear_combination ((k : ℂ) * (z : ℂ) ^ 2 / 2) * hsv'
    rw [e, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ?_
    rw [Real.exp_add]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hR : (Real.pi : ℂ) / -b = ((Real.pi / ((1 + k * v) / 2) : ℝ) : ℂ) := by
    rw [hb]; push_cast; ring
  have hE : d - c ^ 2 / (4 * b) = ((-(k * u ^ 2 / (2 * (1 + k * v))) : ℝ) : ℂ) := by
    rw [hb, hc, hd]
    push_cast
    have hsv' : ((Real.sqrt v : ℝ) : ℂ) ^ 2 = (v : ℂ) := by exact_mod_cast hsv
    have hq' : (1 + (k : ℂ) * v) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp
    linear_combination ((4 : ℂ) * k ^ 2 * u ^ 2) * hsv'
  rw [integral_cexp_quadratic hbre, hR, hE, ← Complex.ofReal_exp] at hC
  have hcp : ((Real.pi / ((1 + k * v) / 2) : ℝ) : ℂ) ^ (1 / 2 : ℂ)
      = (((Real.pi / ((1 + k * v) / 2)) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [hcp, ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hC
  have hfin := Complex.ofReal_injective hC
  rw [hfin]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have e1 : (Real.pi / ((1 + k * v) / 2)) ^ (1 / 2 : ℝ) * (1 / Real.sqrt (2 * Real.pi))
      = (1 + k * v) ^ (-(1 / 2 : ℝ)) := by
    rw [show Real.pi / ((1 + k * v) / 2) = 2 * Real.pi / (1 + k * v) by field_simp,
      Real.div_rpow h2pi.le hq.le, Real.sqrt_eq_rpow, Real.rpow_neg hq.le]
    have : (2 * Real.pi) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h2pi _).ne'
    field_simp
  rw [mul_right_comm, e1]

/-- IV.07.C01, the step "the aggregation gives this change": under the Gaussian aggregation with drift
`c ≠ 0` and diffusion `D ≥ 0` over a forward interval `s ≥ 0`, which replaces `x` by
`e^{-cs} x + √v Z` with `v = (D/c)(1 - e^{-2cs}) ≥ 0`, the weight `e^{-k x² / 2}` with `1/k = y > 0` goes
to a multiple of `e^{-x² / (2 Φ_s(y))}`: the parameter `y = 1/k` changes to `Φ_s(y)`. -/
theorem gaussian_aggregation_parameter (c D s y x : ℝ) (hc : c ≠ 0) (hy : 0 < y) (hD : 0 ≤ D)
    (hs : 0 ≤ s) :
    0 ≤ D / c * (1 - Real.exp (-(2 * c * s)))
      ∧ ∫ z : ℝ, Real.exp (-(1 / y * (Real.exp (-(c * s)) * x
            + Real.sqrt (D / c * (1 - Real.exp (-(2 * c * s)))) * z) ^ 2 / 2))
          * (Real.exp (-(z ^ 2 / 2)) / Real.sqrt (2 * Real.pi))
        = (1 + 1 / y * (D / c * (1 - Real.exp (-(2 * c * s))))) ^ (-(1 / 2 : ℝ))
          * Real.exp (-(x ^ 2 / (2 * parameterStep c D s y))) := by
  have hv : 0 ≤ D / c * (1 - Real.exp (-(2 * c * s))) := by
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · have h1 : 1 ≤ Real.exp (-(2 * c * s)) := Real.one_le_exp (by nlinarith)
      exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonneg_of_nonpos hD hneg.le) (by linarith)
    · have h1 : Real.exp (-(2 * c * s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      exact mul_nonneg (div_nonneg hD hpos.le) (by linarith)
  refine ⟨hv, ?_⟩
  rw [gaussian_aggregation (1 / y) _ _ (by positivity) hv]
  congr 2
  set v := D / c * (1 - Real.exp (-(2 * c * s))) with hvdef
  have hq : 0 < 1 + 1 / y * v := by positivity
  have he : Real.exp (-(c * s)) ^ 2 * Real.exp (2 * c * s) = 1 := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, show -(c * s) + -(c * s) + 2 * c * s = 0 by ring,
      Real.exp_zero]
  have he2 : Real.exp (-(2 * c * s)) * Real.exp (2 * c * s) = 1 := by
    rw [← Real.exp_add, show -(2 * c * s) + 2 * c * s = 0 by ring, Real.exp_zero]
  have hstep : parameterStep c D s y = Real.exp (2 * c * s) * (y + v) := by
    unfold parameterStep
    rw [hvdef]
    have : D / c * (Real.exp (2 * c * s) - 1)
        = Real.exp (2 * c * s) * (D / c * (1 - Real.exp (-(2 * c * s)))) := by
      have : Real.exp (2 * c * s) * (1 - Real.exp (-(2 * c * s))) = Real.exp (2 * c * s) - 1 := by
        rw [mul_sub, mul_one, mul_comm (Real.exp (2 * c * s)) (Real.exp (-(2 * c * s))), he2]
      rw [mul_left_comm, this]
    rw [this]; ring
  have hyv : 0 < y + v := by positivity
  have hE : 0 < Real.exp (2 * c * s) := Real.exp_pos _
  rw [hstep, mul_pow]
  generalize Real.exp (-(c * s)) = E1 at he ⊢
  generalize Real.exp (2 * c * s) = X1 at he hE ⊢
  field_simp
  linear_combination (-(x ^ 2)) * he

end GaussianAggregation

/-! ## The number of quanta in an eigenvector of the lowering operator (IV.03.T04) -/

section CoherentWeights

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- IV.03.T04, the weights of the number of quanta in an eigenvector of the lowering operator: with the
raising operator the adjoint of the lowering operator, `[a, a†] = 1` and a unit state `ψ₀` without quanta,
the vectors `(a†)^n ψ₀` have squared norm `n!`, and for `a ψ = α ψ` the weight of the number `n` in `ψ`,
`|⟨(a†)^n ψ₀, ψ⟩|² / n!`, is `|α|^{2n} / n!` times the weight of the number nought. -/
theorem lowering_eigenvector_number_weights (a ad : V →ₗ[ℂ] V) (h : a * ad - ad * a = 1)
    (hadj : ∀ x y, inner ℂ (ad x) y = inner ℂ x (a y)) (ψ₀ : V) (h0 : a ψ₀ = 0) (hψ₀ : ‖ψ₀‖ = 1)
    (ψ : V) (α : ℂ) (hψ : a ψ = α • ψ) (n : ℕ) :
    ‖(ad ^ n) ψ₀‖ ^ 2 = (n.factorial : ℝ)
      ∧ ‖inner ℂ ((ad ^ n) ψ₀) ψ‖ ^ 2 / n.factorial
        = (‖α‖ ^ 2) ^ n / n.factorial * ‖inner ℂ ψ₀ ψ‖ ^ 2 := by
  have hc : ∀ x, a (ad x) = ad (a x) + x := by
    intro x
    have := congrArg (fun f : V →ₗ[ℂ] V => f x) h
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, one_apply_eq_self] at this
    rw [sub_eq_iff_eq_add] at this
    rw [this, add_comm]
  have hpow : ∀ m : ℕ, (ad ^ (m + 1)) ψ₀ = ad ((ad ^ m) ψ₀) := by
    intro m
    rw [pow_succ', mul_apply_eq_comp]
  have hlow : ∀ m : ℕ, a (ad ((ad ^ m) ψ₀)) = ((m : ℂ) + 1) • (ad ^ m) ψ₀ := by
    intro m
    induction m with
    | zero => simp [hc, h0]
    | succ m ih =>
      rw [hc, hpow, ih, map_smul]
      push_cast
      module
  have hnorm : ∀ m : ℕ, ‖(ad ^ m) ψ₀‖ ^ 2 = (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero => simp [hψ₀]
    | succ m ih =>
      have e : inner ℂ ((ad ^ (m + 1)) ψ₀) ((ad ^ (m + 1)) ψ₀)
          = ((m : ℂ) + 1) * inner ℂ ((ad ^ m) ψ₀) ((ad ^ m) ψ₀) := by
        rw [hpow, hadj, hlow, inner_smul_right]
      have e2 := congrArg Complex.re e
      rw [show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at e2
      have n1 : (inner ℂ ((ad ^ (m + 1)) ψ₀) ((ad ^ (m + 1)) ψ₀)).re = ‖(ad ^ (m + 1)) ψ₀‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) _
      have n2 : (inner ℂ ((ad ^ m) ψ₀) ((ad ^ m) ψ₀)).re = ‖(ad ^ m) ψ₀‖ ^ 2 :=
        inner_self_eq_norm_sq (𝕜 := ℂ) _
      rw [n1, n2, ih] at e2
      rw [e2, Nat.factorial_succ]
      push_cast
      ring
  have hinner : ∀ m : ℕ, inner ℂ ((ad ^ m) ψ₀) ψ = α ^ m * inner ℂ ψ₀ ψ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [hpow, hadj, hψ, inner_smul_right, ih]
      ring
  refine ⟨hnorm n, ?_⟩
  rw [hinner n, norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
  ring

/-- IV.03.T04, "the number of quanta has the weights `e^{-|α|²} |α|^{2n} / n!`": under the premises of
`lowering_eigenvector_number_weights`, if the weights of the numbers of quanta in the unit state `ψ` add
to one (the number states are complete, the representation with one state without quanta), the weight of
the number `n` is `e^{-|α|²} |α|^{2n} / n!`. -/
theorem lowering_eigenvector_poisson_weights (a ad : V →ₗ[ℂ] V) (h : a * ad - ad * a = 1)
    (hadj : ∀ x y, inner ℂ (ad x) y = inner ℂ x (a y)) (ψ₀ : V) (h0 : a ψ₀ = 0) (hψ₀ : ‖ψ₀‖ = 1)
    (ψ : V) (α : ℂ) (hψ : a ψ = α • ψ)
    (hcomplete : HasSum (fun n : ℕ => ‖inner ℂ ((ad ^ n) ψ₀) ψ‖ ^ 2 / n.factorial) 1) (n : ℕ) :
    ‖inner ℂ ((ad ^ n) ψ₀) ψ‖ ^ 2 / n.factorial
      = Real.exp (-‖α‖ ^ 2) * ((‖α‖ ^ 2) ^ n / n.factorial) := by
  have hw := fun m => (lowering_eigenvector_number_weights a ad h hadj ψ₀ h0 hψ₀ ψ α hψ m).2
  have hexp : HasSum (fun m : ℕ => (‖α‖ ^ 2) ^ m / (m.factorial : ℝ)) (Real.exp (‖α‖ ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (‖α‖ ^ 2)
  have hsum := hexp.mul_right (‖inner ℂ ψ₀ ψ‖ ^ 2)
  have huniq := hcomplete.unique (hsum.congr_fun fun m => hw m)
  have hw0 : ‖inner ℂ ψ₀ ψ‖ ^ 2 = Real.exp (-‖α‖ ^ 2) := by
    rw [Real.exp_neg]
    have hpos := Real.exp_pos (‖α‖ ^ 2)
    field_simp
    linarith
  rw [hw n, hw0]
  ring

end CoherentWeights

/-! ## The wave equation keeps the span of the first band (after IV.08.T05) -/

section WaveKeepsSpan

open PhaseOne.CoverageCorrespondences

/-- After IV.08.T05, the step "this span is invariant under the evolution `U_t` of the wave equation":
for every pair of a displacement `u₀` and a rate `v₀` in the span of the waves `cos (k x)` with
`0 ≤ k a < π`, there is a solution `u` of the wave equation `∂_t² u = c² ∂_x² u`, with rate `w = ∂_t u`,
that starts from the pair and stays in the span, displacement and rate, at every time. -/
theorem wave_equation_keeps_first_band (a c : ℝ) (u₀ v₀ : ℝ → ℝ) (hu₀ : u₀ ∈ firstBandSpan a)
    (hv₀ : v₀ ∈ firstBandSpan a) :
    ∃ u w : ℝ → ℝ → ℝ, u 0 = u₀ ∧ w 0 = v₀
      ∧ (∀ t, u t ∈ firstBandSpan a ∧ w t ∈ firstBandSpan a)
      ∧ (∀ t x, HasDerivAt (fun τ => u τ x) (w t x) t)
      ∧ (∀ t x, HasDerivAt (fun τ => w τ x) (c ^ 2 * iteratedDeriv 2 (u t) x) t) := by
  let Sol : (ℝ → ℝ) → (ℝ → ℝ) → Prop := fun f g =>
    ∃ u w p q : ℝ → ℝ → ℝ, u 0 = f ∧ w 0 = g
      ∧ (∀ t, u t ∈ firstBandSpan a ∧ w t ∈ firstBandSpan a)
      ∧ (∀ t x, HasDerivAt (fun τ => u τ x) (w t x) t)
      ∧ (∀ t x, HasDerivAt (fun τ => w τ x) (c ^ 2 * q t x) t)
      ∧ (∀ t x, HasDerivAt (u t) (p t x) x)
      ∧ (∀ t x, HasDerivAt (p t) (q t x) x)
  have hzero : Sol 0 0 :=
    ⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ _ => 0, rfl, rfl,
      fun _ => ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩,
      fun _ _ => hasDerivAt_const _ _, fun _ _ => by simpa using hasDerivAt_const _ (0 : ℝ),
      fun _ _ => hasDerivAt_const _ _, fun _ _ => hasDerivAt_const _ _⟩
  have hadd : ∀ f g f' g', Sol f g → Sol f' g' → Sol (f + f') (g + g') := by
    rintro f g f' g' ⟨u, w, p, q, h1, h2, h3, h4, h5, h6, h7⟩ ⟨u', w', p', q', h1', h2', h3', h4', h5', h6', h7'⟩
    refine ⟨fun t x => u t x + u' t x, fun t x => w t x + w' t x, fun t x => p t x + p' t x,
      fun t x => q t x + q' t x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← h1, ← h1']; rfl
    · rw [← h2, ← h2']; rfl
    · exact fun t => ⟨Submodule.add_mem _ (h3 t).1 (h3' t).1, Submodule.add_mem _ (h3 t).2 (h3' t).2⟩
    · exact fun t x => (h4 t x).add (h4' t x)
    · exact fun t x => ((h5 t x).add (h5' t x)).congr_deriv (by ring)
    · exact fun t x => (h6 t x).add (h6' t x)
    · exact fun t x => (h7 t x).add (h7' t x)
  have hsmul : ∀ (r : ℝ) f g, Sol f g → Sol (r • f) (r • g) := by
    rintro r f g ⟨u, w, p, q, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨fun t x => r * u t x, fun t x => r * w t x, fun t x => r * p t x,
      fun t x => r * q t x, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← h1]; rfl
    · rw [← h2]; rfl
    · exact fun t => ⟨Submodule.smul_mem _ r (h3 t).1, Submodule.smul_mem _ r (h3 t).2⟩
    · exact fun t x => (h4 t x).const_mul r
    · exact fun t x => ((h5 t x).const_mul r).congr_deriv (by ring)
    · exact fun t x => (h6 t x).const_mul r
    · exact fun t x => (h7 t x).const_mul r
  have hgen : ∀ k : {k : ℝ // 0 ≤ k * a ∧ k * a < Real.pi},
      Sol (fun x : ℝ => Real.cos (k * x)) 0 ∧ Sol 0 (fun x : ℝ => Real.cos (k * x)) := by
    rintro ⟨k, hk⟩
    have hmem : (fun x : ℝ => Real.cos (k * x)) ∈ firstBandSpan a :=
      Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    have hmemr : ∀ r : ℝ, (fun x : ℝ => Real.cos (k * x) * r) ∈ firstBandSpan a := by
      intro r
      have e : (fun x : ℝ => Real.cos (k * x) * r) = r • (fun x : ℝ => Real.cos (k * x)) := by
        funext x; simp [mul_comm]
      rw [e]; exact Submodule.smul_mem _ r hmem
    have hcos : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => Real.cos (c * k * τ))
        (-(c * k) * Real.sin (c * k * t)) t := fun t =>
      (((hasDerivAt_id t).const_mul (c * k)).cos).congr_deriv (by simp; ring)
    have hsin : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => Real.sin (c * k * τ))
        (c * k * Real.cos (c * k * t)) t := fun t =>
      (((hasDerivAt_id t).const_mul (c * k)).sin).congr_deriv (by simp; ring)
    have hcosx : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.cos (k * y)) (-k * Real.sin (k * x)) x :=
      fun x => (((hasDerivAt_id x).const_mul k).cos).congr_deriv (by simp; ring)
    have hsinx : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.sin (k * y)) (k * Real.cos (k * x)) x :=
      fun x => (((hasDerivAt_id x).const_mul k).sin).congr_deriv (by simp; ring)
    constructor
    · refine ⟨fun t x => Real.cos (k * x) * Real.cos (c * k * t),
        fun t x => Real.cos (k * x) * (-(c * k) * Real.sin (c * k * t)),
        fun t x => -k * Real.sin (k * x) * Real.cos (c * k * t),
        fun t x => -k * (k * Real.cos (k * x)) * Real.cos (c * k * t), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · funext x; simp
      · funext x; simp
      · exact fun t => ⟨hmemr _, hmemr _⟩
      · exact fun t x => (hcos t).const_mul _
      · exact fun t x => (((hsin t).const_mul (-(c * k))).const_mul (Real.cos (k * x))).congr_deriv
          (by ring)
      · exact fun t x => (hcosx x).mul_const _
      · exact fun t x => ((hsinx x).const_mul (-k)).mul_const _
    · set F : ℝ → ℝ := fun t => if c * k = 0 then t else Real.sin (c * k * t) / (c * k) with hF
      have hF' : ∀ t : ℝ, HasDerivAt F (Real.cos (c * k * t)) t := by
        intro t
        by_cases h0 : c * k = 0
        · have e : F = fun t => t := by funext t; simp [hF, h0]
          rw [e, h0, zero_mul, Real.cos_zero]
          exact hasDerivAt_id t
        · have e : F = fun t => Real.sin (c * k * t) / (c * k) := by funext t; simp [hF, h0]
          rw [e]
          exact ((hsin t).div_const (c * k)).congr_deriv (mul_div_cancel_left₀ _ h0)
      have hcos' : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => Real.cos (c * k * τ))
          (-(c * k) ^ 2 * F t) t := by
        intro t
        refine (hcos t).congr_deriv ?_
        by_cases h0 : c * k = 0
        · simp [hF, h0]
        · simp only [hF, h0, ite_false]
          field_simp
      refine ⟨fun t x => Real.cos (k * x) * F t,
        fun t x => Real.cos (k * x) * Real.cos (c * k * t),
        fun t x => -k * Real.sin (k * x) * F t,
        fun t x => -k * (k * Real.cos (k * x)) * F t, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · funext x; simp [hF]
      · funext x; simp
      · exact fun t => ⟨hmemr _, hmemr _⟩
      · exact fun t x => (hF' t).const_mul _
      · exact fun t x => ((hcos' t).const_mul (Real.cos (k * x))).congr_deriv (by ring)
      · exact fun t x => (hcosx x).mul_const _
      · exact fun t x => ((hsinx x).const_mul (-k)).mul_const _
  have h1 : ∀ f ∈ firstBandSpan a, Sol f 0 := by
    intro f hf
    refine Submodule.span_induction (p := fun f _ => Sol f 0) ?_ hzero ?_ ?_ hf
    · rintro _ ⟨k, rfl⟩
      exact (hgen k).1
    · intro f g _ _ hf hg
      have := hadd f 0 g 0 hf hg
      rwa [add_zero] at this
    · intro r f _ hf
      have := hsmul r f 0 hf
      rwa [smul_zero] at this
  have h2 : ∀ g ∈ firstBandSpan a, Sol 0 g := by
    intro g hg
    refine Submodule.span_induction (p := fun g _ => Sol 0 g) ?_ hzero ?_ ?_ hg
    · rintro _ ⟨k, rfl⟩
      exact (hgen k).2
    · intro f g _ _ hf hg
      have := hadd 0 f 0 g hf hg
      rwa [add_zero] at this
    · intro r f _ hf
      have := hsmul r 0 f hf
      rwa [smul_zero] at this
  have hsol : Sol u₀ v₀ := by
    have := hadd u₀ 0 0 v₀ (h1 u₀ hu₀) (h2 v₀ hv₀)
    rwa [add_zero, zero_add] at this
  obtain ⟨u, w, p, q, e1, e2, e3, e4, e5, e6, e7⟩ := hsol
  refine ⟨u, w, e1, e2, e3, e4, fun t x => ?_⟩
  have hd : deriv (u t) = p t := funext fun y => (e6 t y).deriv
  have hq : iteratedDeriv 2 (u t) x = q t x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd]
    exact (e7 t x).deriv
  rw [hq]
  exact e5 t x

end WaveKeepsSpan

/-! ## A classical ensemble of amplitudes (IV.03.X02, IV.09.T02) -/

/-- IV.03.X02 and IV.09.T02, the remark "for a random amplitude
`⟨|α|²⟩ = |⟨α⟩|² + Var α`": for finitely many amplitudes `α_i` with weights `p_i` of sum one, the mean of
the squared modulus is the squared modulus of the mean plus the variance. -/
theorem ensemble_amplitude_identity {ι : Type*} (s : Finset ι) (p : ι → ℝ) (α : ι → ℂ)
    (hsum : ∑ i ∈ s, p i = 1) :
    ∑ i ∈ s, p i * ‖α i‖ ^ 2
      = ‖∑ i ∈ s, (p i : ℂ) * α i‖ ^ 2 + ∑ i ∈ s, p i * ‖α i - ∑ j ∈ s, (p j : ℂ) * α j‖ ^ 2 := by
  set m : ℂ := ∑ j ∈ s, (p j : ℂ) * α j with hm
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hre : m.re = ∑ i ∈ s, p i * (α i).re := by
    rw [hm, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by simp
  have him : m.im = ∑ i ∈ s, p i * (α i).im := by
    rw [hm, Complex.im_sum]
    exact Finset.sum_congr rfl fun i _ => by simp
  have e : ∀ i, p i * ‖α i - m‖ ^ 2
      = p i * ‖α i‖ ^ 2 - 2 * m.re * (p i * (α i).re) - 2 * m.im * (p i * (α i).im)
        + p i * (m.re ^ 2 + m.im ^ 2) := by
    intro i
    rw [hsq, hsq, Complex.sub_re, Complex.sub_im]; ring
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, ← hre, ← him, hsq m]
  ring

/-! ## A rest level that carries no mass, in any dimension (IV.01.X01) -/

section QuadraticBranch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- IV.01.X01, "the gradient of the branch in more than one dimension": for the branch
`a ω = b |k|² + V` with `a ≠ 0`, `b ≠ 0`, in any dimension, the gradient of `ω` is the rate of place
`(2 b / a) k`, whose derivative is `2 b / a` times the identity at every `k`, so that the inertia
`a / (2 b / a) = a² / (2 b)` is the same for every level `V`. -/
theorem quadratic_branch_any_dimension (a b V : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (k : E) :
    HasFDerivAt (fun κ : E => (b * ‖κ‖ ^ 2 + V) / a) (innerSL ℝ ((2 * b / a) • k)) k
      ∧ HasFDerivAt (fun κ : E => (2 * b / a) • κ) ((2 * b / a) • ContinuousLinearMap.id ℝ E) k
      ∧ a / (2 * b / a) = a ^ 2 / (2 * b) := by
  refine ⟨?_, (hasFDerivAt_id k).const_smul (2 * b / a), by field_simp⟩
  have h := (((hasStrictFDerivAt_norm_sq k).hasFDerivAt.const_mul b).add_const V).const_mul a⁻¹
  have e : innerSL ℝ ((2 * b / a) • k) = a⁻¹ • b • (2 • innerSL ℝ k) := by
    ext y
    simp
    field_simp
  rw [e]
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun κ => ?_)
  simp only
  field_simp

end QuadraticBranch

/-! ## A state of two components is not a state of definite values (IV.09.T03 (6)) -/

section DefiniteValues

open AbstractPhysics.Unification.QuantumClassicalCorrespondence AbstractPhysics.AbstractStructure.Action

/-- IV.09.T03 (6), "the mean of the square of a reading `m · σ` is `|m|²`, which differs from `(r · m)²`
unless `|r · m| = |m|`": for the state of the vector `r`, `Tr (ρ (m · σ)²) = |m|²`, and `(r · m)² = |m|²`
exactly when `|r · m| = |m|`. -/
theorem state_square_reading (r m : Fin 3 → ℝ) :
    (stateOfVector r * (dirMatrix m * dirMatrix m)).trace = ((m ⬝ᵥ m : ℝ) : ℂ)
      ∧ ((r 0 * m 0 + r 1 * m 1 + r 2 * m 2) ^ 2 = m ⬝ᵥ m
        ↔ |r 0 * m 0 + r 1 * m 1 + r 2 * m 2| = Real.sqrt (m ⬝ᵥ m)) := by
  constructor
  · rw [dirMatrix_sq, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, state_trace, smul_eq_mul,
      mul_one]
  · have hnn : 0 ≤ m ⬝ᵥ m := by
      simp only [dotProduct, Fin.sum_univ_three]
      nlinarith [mul_self_nonneg (m 0), mul_self_nonneg (m 1), mul_self_nonneg (m 2)]
    constructor
    · intro h
      rw [← h, Real.sqrt_sq_eq_abs]
    · intro h
      rw [← sq_abs, h, Real.sq_sqrt hnn]

end DefiniteValues

/-! ## Equality as states for every preparation (IV.04.T01 (4), second sentence) -/

section NoRepeatedValue

open Matrix

open scoped ComplexOrder

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- A self-adjoint projection of non-zero trace keeps a unit vector. -/
theorem sector_unit_vector (P : Matrix n n ℂ) (hH : P.IsHermitian) (hPP : P * P = P)
    (hd : P.trace ≠ 0) : ∃ w : n → ℂ, P *ᵥ w = w ∧ star w ⬝ᵥ w = 1 := by
  obtain ⟨j, hj⟩ : ∃ j, P j j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hd (by simp [Matrix.trace, hall])
  set v : n → ℂ := P *ᵥ Pi.single j 1 with hv
  have hPv : P *ᵥ v = v := by rw [hv, Matrix.mulVec_mulVec, hPP]
  have hvv : star v ⬝ᵥ v = P j j := by
    rw [hv, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hH.eq, hPP]
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]
  have hpsd : P.PosSemidef := by
    have := Matrix.posSemidef_conjTranspose_mul_self P
    rwa [hH.eq, hPP] at this
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 (hpsd.diag_nonneg (i := j))
  set x : ℝ := (P j j).re with hx
  have hPx : P j j = (x : ℂ) := Complex.ext rfl (by simpa using h2.symm)
  have hxpos : 0 < x := lt_of_le_of_ne h1 fun h0 => hj (by rw [hPx, ← h0]; simp)
  refine ⟨((Real.sqrt x)⁻¹ : ℂ) • v, ?_, ?_⟩
  · rw [Matrix.mulVec_smul, hPv]
  · rw [star_smul, smul_dotProduct, dotProduct_smul, hvv, hPx]
    simp only [smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hxpos.le]
    have : (x : ℂ) ≠ 0 := by exact_mod_cast hxpos.ne'
    field_simp

/-- IV.04.T01 (4), the second sentence: for self-adjoint, pairwise orthogonal sectors of non-zero trace,
the limit of the time average equals the statistical state for every preparation (every positive
semidefinite `ρ` of trace one) exactly when every sector has dimension one, that is, when no value of the
label is repeated. -/
theorem dephase_eq_statState_all_iff (P : ι → Matrix n n ℂ) (hH : ∀ i, (P i).IsHermitian)
    (hP : ∀ i j, P i * P j = if i = j then P i else 0) (hd : ∀ i, (P i).trace ≠ 0) :
    (∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 →
        PhaseOne.dephase P ρ = PhaseOne.statState P ρ)
      ↔ ∀ i, (P i).trace = 1 := by
  have hPP : ∀ i, P i * P i = P i := fun i => by simpa using hP i i
  have hR : ∀ i, ∃ w : n → ℂ, (vecMulVec w (star w)).PosSemidef ∧ (vecMulVec w (star w)).trace = 1
      ∧ P i * vecMulVec w (star w) = vecMulVec w (star w)
      ∧ vecMulVec w (star w) * P i = vecMulVec w (star w)
      ∧ vecMulVec w (star w) * vecMulVec w (star w) = vecMulVec w (star w) := by
    intro i
    obtain ⟨w, hw1, hw2⟩ := sector_unit_vector (P i) (hH i) (hPP i) (hd i)
    refine ⟨w, Matrix.posSemidef_vecMulVec_self_star w, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.trace_vecMulVec, dotProduct_comm, hw2]
    · rw [Matrix.mul_vecMulVec, hw1]
    · rw [Matrix.vecMulVec_mul]
      have : star w ᵥ* P i = star w := by
        have h := Matrix.star_mulVec (P i) w
        rw [hw1, (hH i).eq] at h
        exact h.symm
      rw [this]
    · rw [Matrix.vecMulVec_mul_vecMulVec, hw2, one_smul]
  constructor
  · intro h i
    obtain ⟨w, hpsd, htr, hl, hr, hsq⟩ := hR i
    set R := vecMulVec w (star w) with hRdef
    obtain ⟨c, hc⟩ := (dephase_eq_statState_iff P hP hd R).1 (h R hpsd htr) i
    rw [hl, hr] at hc
    have ht : (1 : ℂ) = c * (P i).trace := by rw [← htr, hc, Matrix.trace_smul, smul_eq_mul]
    have hne : P i ≠ 0 := fun h0 => hd i (by rw [h0, Matrix.trace_zero])
    have hcc : (c * c - c) • P i = 0 := by
      have h2 := hsq
      rw [hc, Matrix.smul_mul, Matrix.mul_smul, hPP, smul_smul] at h2
      rw [sub_smul, h2, sub_self]
    have hc1 : c = 1 := by
      rcases smul_eq_zero.1 hcc with h3 | h3
      · have h4 : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact h3
        rcases mul_eq_zero.1 h4 with h5 | h5
        · rw [h5, zero_mul] at ht; exact absurd ht one_ne_zero
        · exact sub_eq_zero.1 h5
      · exact absurd h3 hne
    rw [hc1, one_mul] at ht
    exact ht.symm
  · intro h ρ _ _
    refine (dephase_eq_statState_iff P hP hd ρ).2 fun i => ?_
    obtain ⟨w, hpsd, htr, hl, hr, hsq⟩ := hR i
    set R := vecMulVec w (star w) with hRdef
    have hS : P i - R = 0 := by
      refine Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 ?_
      have hSH : (P i - R)ᴴ = P i - R := by
        rw [Matrix.conjTranspose_sub, (hH i).eq, hpsd.isHermitian.eq]
      rw [hSH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, hl, hr, hsq, sub_self, sub_zero,
        Matrix.trace_sub, h i, htr, sub_self]
    have hPR : P i = R := sub_eq_zero.1 hS
    refine ⟨(star w ᵥ* ρ) ⬝ᵥ w, ?_⟩
    rw [hPR, hRdef, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]

end NoRepeatedValue

end PhaseOne.CoverageCorrespondencesFurther
