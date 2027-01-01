import Mathlib
import PhaseOne.CoverageClassical
import AbstractPhysics.AbstractStructure.Action.RotationAlgebra
import AbstractPhysics.AbstractStructure.Statistics.Covariance
import AbstractPhysics.ClassicalPhysics.Mechanics.NewtonAndHamiltonHistories

/-!
# Further steps of the derivations of Paper II (classical physics)

Statements with complete proofs for steps of "Abstract Physics II: Classical Physics": the steps
from the group law of premise K1, motions and solutions on an interval of times, bodies with
different masses, observables and Hamiltonians that depend on time, every direction and a general
constant in three dimensions, fields with the regularity of the paper, the Euler–Lagrange equation
of a charge with the derivatives of the coupling computed, and the missing clauses of the
statistical and thermal statements. The theorems, by statement:

* II.02.T01: `reflection_inverse_is_opposite_member`, `one_parameter_group_generator_form`.
* II.02.T02: `reflection_group_is_exponential`, `one_parameter_group_is_exponential`,
  `circular_member_coefficients`, `members_tend_to_shear`.
* II.02.C01: `group_law_gives_linear_equation`, `one_parameter_group_is_exponential`,
  `reflection_group_is_exponential`.
* II.02.C04: `boost_brackets_general_constant`, `exp_boost_generator`,
  `members_distinct_directions_do_not_commute`,
  `generated_members_distinct_directions_do_not_commute`, `member_along_keeps_relation`,
  `composite_members_keep_relation`, `boostGenerator_one`.
* II.03.T02: `free_fall_hamiltonian_gradients`, `free_fall_energy_constant_on_interval`,
  `free_fall_acceleration_local`, `free_fall_universal_motion_local`,
  `free_fall_acceleration_time_dependent`.
* II.03.C04: `flux_law_general_solution_on_interval`, `flux_profile_on_exterior`.
* II.05.T01: `hamiltonian_partial_derivatives`, `canonical_iff_newton_on_interval`.
* II.05.T03: `newtonian_energy_constant_on_interval`, `newtonian_energy_constant_masses`.
* II.05.T04: `conserved_iff_bracket_zero_time_dependent`,
  `function_of_differences_translation_invariant`, `total_momentum_constant`,
  `function_of_distances_rotation_invariant`, `rotation_invariant_moments_sum_zero`,
  `angular_momentum_constant`.
* II.05.X01: `damped_force_has_no_potential`.
* II.05.P02: `newton_actions_distinct`.
* II.05.T06: `skew_family_rate_skew`, `skew_square_symmetric`, `frame_second_rate_local`,
  `frame_lengths_constant`, `turning_triple_product`, `turning_square_eigenvalue_double`.
* II.05.T07: `rigid_body_constants_on_interval`.
* II.06.T01: `continuity_of_sources_class_two`.
* II.06.C02: `wave_equations_of_maxwell_form`, `wave_equations_fields_class_two`.
* II.07.T01: `coupling_rate_derivative`, `coupling_place_derivative`,
  `euler_lagrange_iff_force_law`, `kinetic_lagrangian_partial_derivatives`,
  `euler_lagrange_kinetic_iff_force_law`.
* II.08.X01: `weights_are_state`.
* II.08.C02: `detailed_balance_log_form`, `two_level_solution_unique_from_start`.
* II.09.T02: `free_energy_total_differential`.
* II.10.T03: `excited_weight_tendsto_zero`.
* II.10.C08: `system_weights_stay_positive_any_reservoirs`, `lowest_level_not_reached_by_steps`.

The passage from a zero rate to a constant value on an interval, used by several of these, is
`constant_on_interval_of_zero_rate`.
-/

namespace PhaseOne.CoverageClassicalFurther

open Matrix Filter Topology
open PhaseOne.CoverageClassical

section OneParameterGroup

open AbstractPhysics.SpacetimePhysics.Kinematics

local notation "Rfl" => AbstractPhysics.SpacetimePhysics.Kinematics.refl

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- II.02.T01, the step from premise K1: for a family with the group law `J(η₂) J(η₁) = J(η₁ +
η₂)` that the reflection inverts, `(R J(η) R) J(η) = 1`, the member at zero is the identity and
`R J(η) R = J(-η)`. -/
theorem reflection_inverse_is_opposite_member (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hgroup : ∀ η₁ η₂, J η₂ * J η₁ = J (η₁ + η₂))
    (hrefl : ∀ η, Rfl * J η * Rfl * J η = 1) :
    J 0 = 1 ∧ ∀ η, Rfl * J η * Rfl = J (-η) := by
  have h0 : J 0 = 1 := by
    have h := hgroup 0 0
    rw [add_zero] at h
    calc J 0 = (Rfl * J 0 * Rfl * J 0) * J 0 := by rw [hrefl, Matrix.one_mul]
      _ = Rfl * J 0 * Rfl * (J 0 * J 0) := by rw [Matrix.mul_assoc]
      _ = 1 := by rw [h, hrefl]
  refine ⟨h0, fun η => ?_⟩
  have h := hgroup (-η) η
  rw [neg_add_cancel, h0] at h
  calc Rfl * J η * Rfl = Rfl * J η * Rfl * (J η * J (-η)) := by rw [h, Matrix.mul_one]
    _ = (Rfl * J η * Rfl * J η) * J (-η) := by simp only [Matrix.mul_assoc]
    _ = J (-η) := by rw [hrefl, Matrix.one_mul]

/-- II.02.T01, as worded: under K1 (group law, differentiability at zero with derivative `B`,
inversion by the reflection) the generator satisfies `R B R = -B`, its diagonal vanishes, and its
square is `p q` times the identity, with `p`, `q` its two other entries. -/
theorem one_parameter_group_generator_form (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hgroup : ∀ η₁ η₂, J η₂ * J η₁ = J (η₁ + η₂))
    (hrefl : ∀ η, Rfl * J η * Rfl * J η = 1)
    (hJ : ∀ i j, HasDerivAt (fun η => J η i j) (B i j) 0) :
    Rfl * B * Rfl = -B ∧ B = !![0, B 0 1; B 1 0, 0] ∧ B * B = (B 0 1 * B 1 0) • 1 := by
  have hodd := group_law_generator_odd J B hJ (reflection_inverse_is_opposite_member J hgroup hrefl).2
  have hB : B = !![B 0 0, B 0 1; B 1 0, B 1 1] := Matrix.eta_fin_two B
  have hd : B 0 0 = 0 ∧ B 1 1 = 0 := by
    rw [hB] at hodd
    exact (generator_form _ _ _ _).mp hodd
  have hB' : B = !![0, B 0 1; B 1 0, 0] :=
    calc B = !![B 0 0, B 0 1; B 1 0, B 1 1] := hB
      _ = !![0, B 0 1; B 1 0, 0] := by rw [hd.1, hd.2]
  refine ⟨hodd, hB', ?_⟩
  rw [hB']
  simpa using generator_square (B 0 1) (B 1 0)

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- II.02.C01, the step from the group law of K1, for square matrices of any size: a family with
`J(η₂) J(η₁) = J(η₁ + η₂)` and the derivative `B` at zero satisfies `J'(η) = J(η) B` at every
`η`. -/
theorem group_law_gives_linear_equation (J : ℝ → Matrix n n ℝ) (B : Matrix n n ℝ)
    (hgroup : ∀ η₁ η₂, J η₂ * J η₁ = J (η₁ + η₂))
    (hJ : ∀ i j, HasDerivAt (fun η => J η i j) (B i j) 0) (η : ℝ) (i j : n) :
    HasDerivAt (fun x => J x i j) ((J η * B) i j) η := by
  have e : (fun x => J x i j) = fun x => ∑ k, J η i k * J (x - η) k j := by
    funext x
    rw [← Matrix.mul_apply, hgroup, sub_add_cancel]
  rw [e, Matrix.mul_apply]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 : HasDerivAt (fun x => J (x - η) k j) (B k j) η := by
    have h0 : HasDerivAt (fun x => J x k j) (B k j) (η - η) := by simpa using hJ k j
    exact HasDerivAt.comp_sub_const η η h0
  exact h1.const_mul _

/-- II.02.C01 and II.02.T02, that a group under K1 is the exponential of its generator, for
square matrices of any size: a family of invertible matrices with the group law and the derivative
`B` at zero is `J(η) = exp (η B)`. -/
theorem one_parameter_group_is_exponential (J : ℝ → Matrix n n ℝ) (B : Matrix n n ℝ)
    (hgroup : ∀ η₁ η₂, J η₂ * J η₁ = J (η₁ + η₂)) (hunit : IsUnit (J 0))
    (hJ : ∀ i j, HasDerivAt (fun η => J η i j) (B i j) 0) (η : ℝ) :
    J η = NormedSpace.exp (η • B) := by
  have h0 : J 0 = 1 := by
    have h := hgroup 0 0
    rw [add_zero] at h
    obtain ⟨u, hu⟩ := hunit
    rw [← hu] at h ⊢
    have h2 : (u : Matrix n n ℝ) * u = u * 1 := by rw [h, Matrix.mul_one]
    exact u.isUnit.mul_left_cancel h2
  exact generated_group_unique B J (fun x i j => group_law_gives_linear_equation J B hgroup hJ x i j)
    h0 η

/-- II.02.T02 and II.02.C01, under K1 as worded: a one-parameter group that the reflection
inverts is `J(η) = exp (η B)` with `B = (0, p; q, 0)`. -/
theorem reflection_group_is_exponential (J : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hgroup : ∀ η₁ η₂, J η₂ * J η₁ = J (η₁ + η₂))
    (hrefl : ∀ η, Rfl * J η * Rfl * J η = 1)
    (hJ : ∀ i j, HasDerivAt (fun η => J η i j) (B i j) 0) (η : ℝ) :
    J η = NormedSpace.exp (η • (!![0, B 0 1; B 1 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have h0 := (reflection_inverse_is_opposite_member J hgroup hrefl).1
  have hB := (one_parameter_group_generator_form J B hgroup hrefl hJ).2.1
  rw [← hB]
  exact one_parameter_group_is_exponential J B hgroup (by rw [h0]; exact isUnit_one) hJ η

/-- II.02.T02, the form `C I + S B` of the circular member: for `p < 0 < q` the exponential of
`η B` is `cos (μ η) I + (sin (μ η) / μ) B` with `μ = √(-pq)`. -/
theorem circular_member_coefficients (p q η : ℝ) (hp : p < 0) (hq : 0 < q) :
    NormedSpace.exp (η • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      = Real.cos (Real.sqrt (-(p * q)) * η) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
        + (Real.sin (Real.sqrt (-(p * q)) * η) / Real.sqrt (-(p * q))) • !![0, p; q, 0] := by
  rw [exp_generator_circular p q η hp hq]
  have hc2 : 0 < -q / p := by
    rw [neg_div]; exact neg_pos.mpr (div_neg_of_pos_of_neg hq hp)
  have hm2 : 0 < -(p * q) := neg_pos.mpr (mul_neg_of_neg_of_pos hp hq)
  set c := Real.sqrt (-q / p) with hcdef
  set μ := Real.sqrt (-(p * q)) with hμdef
  have hc : 0 < c := Real.sqrt_pos.mpr hc2
  have hμ : 0 < μ := Real.sqrt_pos.mpr hm2
  have hcs : c ^ 2 = -q / p := Real.sq_sqrt hc2.le
  have hμs : μ ^ 2 = -(p * q) := Real.sq_sqrt hm2.le
  have hp0 : p ≠ 0 := hp.ne
  have h2 : μ = -p * c := by
    have h : μ ^ 2 = (-p * c) ^ 2 := by rw [mul_pow, hcs, hμs]; field_simp
    have hpc : 0 < -p * c := mul_pos (neg_pos.mpr hp) hc
    nlinarith [sq_nonneg (μ - -p * c), sq_nonneg (μ + -p * c)]
  have h1 : c * μ = q := by
    rw [h2]
    have : c * (-p * c) = -p * c ^ 2 := by ring
    rw [this, hcs]; field_simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · rw [h2]; field_simp
  · rw [← h1]; field_simp

/-- II.02.T02, the limit of the matrices: as the entries `(p, q)` of the generator tend to
`(p₀, q₀)` with `p₀ q₀ = 0`, the members `exp (η B)` tend to the shear `I + η B₀`, entry by entry
and uniformly for `|η| ≤ M`. No sign of `p q` is assumed, so the statement covers the approach from
the hyperbolic and from the circular side. -/
theorem members_tend_to_shear (p₀ q₀ : ℝ) (h : p₀ * q₀ = 0) (M ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ p q : ℝ, |p - p₀| < δ → |q - q₀| < δ → ∀ η : ℝ, |η| ≤ M → ∀ i j : Fin 2,
      |NormedSpace.exp (η • (!![0, p; q, 0] : Matrix (Fin 2) (Fin 2) ℝ)) i j
        - ((1 : Matrix (Fin 2) (Fin 2) ℝ) + η • !![0, p₀; q₀, 0]) i j| < ε := by
  have hlim : ∀ η : ℝ, NormedSpace.exp (η • (!![0, p₀; q₀, 0] : Matrix (Fin 2) (Fin 2) ℝ))
      = 1 + η • !![0, p₀; q₀, 0] := by
    intro η
    rcases mul_eq_zero.mp h with h0 | h0
    · rw [h0, exp_generator_shear_lower]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
    · rw [h0, exp_generator_shear_upper]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]
  let F : ℝ × ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun z => NormedSpace.exp (z.1 • (!![0, z.2.1; z.2.2, 0] : Matrix (Fin 2) (Fin 2) ℝ))
  have hF : Continuous F := by
    refine NormedSpace.exp_continuous.comp ?_
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  let K : Set (ℝ × ℝ × ℝ) :=
    Set.Icc (-M) M ×ˢ (Metric.closedBall p₀ 1 ×ˢ Metric.closedBall q₀ 1)
  have hK : IsCompact K :=
    isCompact_Icc.prod ((isCompact_closedBall p₀ 1).prod (isCompact_closedBall q₀ 1))
  have hunif : ∀ i j : Fin 2, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ →
      dist (F x i j) (F y i j) < ε := by
    intro i j
    have hc : Continuous fun z => F z i j := hF.matrix_elem i j
    have hu := hK.uniformContinuousOn_of_continuous hc.continuousOn
    exact Metric.uniformContinuousOn_iff.mp hu ε hε
  choose d hd hdK using hunif
  refine ⟨min 1 (min (min (d 0 0) (d 0 1)) (min (d 1 0) (d 1 1))), by
    simp only [gt_iff_lt, lt_min_iff]; exact ⟨one_pos, ⟨hd 0 0, hd 0 1⟩, hd 1 0, hd 1 1⟩, ?_⟩
  intro p q hpd hqd η hη i j
  have hx : (η, p, q) ∈ K := by
    refine ⟨abs_le.mp hη, ?_, ?_⟩
    · simpa [Real.dist_eq] using hpd.le.trans (min_le_left _ _)
    · simpa [Real.dist_eq] using hqd.le.trans (min_le_left _ _)
  have hy : (η, p₀, q₀) ∈ K := by
    refine ⟨abs_le.mp hη, ?_, ?_⟩ <;> simp
  have hdij : min 1 (min (min (d 0 0) (d 0 1)) (min (d 1 0) (d 1 1))) ≤ d i j := by
    fin_cases i <;> fin_cases j <;> simp
  have hdist : dist ((η, p, q) : ℝ × ℝ × ℝ) (η, p₀, q₀) < d i j := by
    rw [Prod.dist_eq, Prod.dist_eq, dist_self]
    simp only [Real.dist_eq]
    have h1 : |p - p₀| < d i j := lt_of_lt_of_le hpd hdij
    have h2 : |q - q₀| < d i j := lt_of_lt_of_le hqd hdij
    exact max_lt (hd i j) (max_lt h1 h2)
  have hfin := hdK i j _ hx _ hy hdist
  have e : F (η, p₀, q₀) = 1 + η • !![0, p₀; q₀, 0] := hlim η
  rw [e, Real.dist_eq] at hfin
  exact hfin

end OneParameterGroup

section ThreeDirections

open AbstractPhysics.SpacetimePhysics.Kinematics

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- II.02.C04: the generator, with respect to the parameter `ζ`, of the transformations along the
direction `i` for a family with the constant `c`: the entry `1 / c` in the row of the time and the
entry `c` in its column. -/
noncomputable def boostGenerator (c : ℝ) (i : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => if a = 0 ∧ b = i.succ then 1 / c else if a = i.succ ∧ b = 0 then c else 0

/-- II.02.C04: the member with parameter `ζ` along the direction `i` for the constant `c`,
extended by the identity on the two transverse components. -/
noncomputable def memberAlong (c : ℝ) (i : Fin 3) (ζ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b =>
    if a = 0 ∧ b = 0 then Real.cosh ζ
    else if a = 0 ∧ b = i.succ then Real.sinh ζ / c
    else if a = i.succ ∧ b = 0 then c * Real.sinh ζ
    else if a = i.succ ∧ b = i.succ then Real.cosh ζ
    else if a = b then 1 else 0

/-- II.02.C04: for the unit constant the generator is the generator `boostGen` of the package. -/
theorem boostGenerator_one (i : Fin 3) :
    boostGenerator 1 i = (boostGen i).map (Int.cast : ℤ → ℝ) := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [boostGenerator, boostGen]

set_option maxHeartbeats 4000000 in
/-- II.02.C04, the brackets for a general constant: with one constant `c ≠ 0` for every
direction, `[B_i, B_j] = J_{ij}` and `[J_{ij}, B_k] = δ_{jk} B_i - δ_{ik} B_j`, for all
directions. -/
theorem boost_brackets_general_constant (c : ℝ) (hc : c ≠ 0) :
    (∀ i j : Fin 3, boostGenerator c i * boostGenerator c j
        - boostGenerator c j * boostGenerator c i = (turnGen i j).map (Int.cast : ℤ → ℝ)) ∧
      ∀ i j k : Fin 3, (turnGen i j).map (Int.cast : ℤ → ℝ) * boostGenerator c k
          - boostGenerator c k * (turnGen i j).map (Int.cast : ℤ → ℝ)
        = (if j = k then boostGenerator c i else 0) - (if i = k then boostGenerator c j else 0) := by
  constructor
  · intro i j
    ext a b
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [boostGenerator, turnGen, Matrix.mul_apply, hc]
  · intro i j k
    ext a b
    have e1 : (if j = k then boostGenerator c i else 0) a b
        = if j = k then boostGenerator c i a b else 0 := by split_ifs <;> rfl
    have e2 : (if i = k then boostGenerator c j else 0) a b
        = if i = k then boostGenerator c j a b else 0 := by split_ifs <;> rfl
    rw [Matrix.sub_apply, Matrix.sub_apply, e1, e2]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases a <;> fin_cases b <;>
      simp [boostGenerator, turnGen, Matrix.mul_apply]

/-- II.02.C04, every direction and a general constant: the member along the direction `i` is the
exponential of `ζ B_i`. -/
theorem exp_boost_generator (c : ℝ) (hc : c ≠ 0) (i : Fin 3) (ζ : ℝ) :
    NormedSpace.exp (ζ • boostGenerator c i) = memberAlong c i ζ := by
  symm
  refine generated_group_unique _ (memberAlong c i) ?_ ?_ ζ
  · intro η a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [memberAlong, boostGenerator, Matrix.mul_apply] <;>
      first
        | exact hasDerivAt_const _ _
        | exact (Real.hasDerivAt_cosh η).congr_deriv (by first | rfl | field_simp)
        | exact ((Real.hasDerivAt_sinh η).div_const c).congr_deriv rfl
        | exact ((Real.hasDerivAt_sinh η).const_mul c).congr_deriv (by field_simp)
  · ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [memberAlong]

/-- II.02.C04, the non-commutation as worded: for one constant `c ≠ 0`, two members with non-zero
parameters along two distinct directions do not commute. -/
theorem members_distinct_directions_do_not_commute (c : ℝ) (hc : c ≠ 0) (i j : Fin 3)
    (hij : i ≠ j) (ζ₁ ζ₂ : ℝ) (h₁ : ζ₁ ≠ 0) (h₂ : ζ₂ ≠ 0) :
    memberAlong c i ζ₁ * memberAlong c j ζ₂ ≠ memberAlong c j ζ₂ * memberAlong c i ζ₁ := by
  intro h
  have hij' := congrFun (congrFun h i.succ) j.succ
  have hs1 : Real.sinh ζ₁ ≠ 0 := fun h0 => h₁ (Real.sinh_eq_zero.mp h0)
  have hs2 : Real.sinh ζ₂ ≠ 0 := fun h0 => h₂ (Real.sinh_eq_zero.mp h0)
  fin_cases i <;> fin_cases j <;>
    simp [memberAlong, Matrix.mul_apply, Fin.sum_univ_four, hc, hs1, hs2] at hij hij'

/-- II.02.C04, the non-commutation for the generated members: `exp (ζ₁ B_i)` and `exp (ζ₂ B_j)`
do not commute for `i ≠ j` and non-zero parameters. -/
theorem generated_members_distinct_directions_do_not_commute (c : ℝ) (hc : c ≠ 0) (i j : Fin 3)
    (hij : i ≠ j) (ζ₁ ζ₂ : ℝ) (h₁ : ζ₁ ≠ 0) (h₂ : ζ₂ ≠ 0) :
    NormedSpace.exp (ζ₁ • boostGenerator c i) * NormedSpace.exp (ζ₂ • boostGenerator c j)
      ≠ NormedSpace.exp (ζ₂ • boostGenerator c j) * NormedSpace.exp (ζ₁ • boostGenerator c i) := by
  rw [exp_boost_generator c hc, exp_boost_generator c hc]
  exact members_distinct_directions_do_not_commute c hc i j hij ζ₁ ζ₂ h₁ h₂

/-- II.02.C04: each member along a direction, for the constant `c`, preserves `ω² - c² |k|²`,
where the reading `(ω, k)` is a row acted on from the right. -/
theorem member_along_keeps_relation (c : ℝ) (hc : c ≠ 0) (i : Fin 3) (ζ : ℝ) (w : Fin 4 → ℝ) :
    (w ᵥ* memberAlong c i ζ) 0 ^ 2
        - c ^ 2 * ∑ l : Fin 3, (w ᵥ* memberAlong c i ζ) l.succ ^ 2
      = w 0 ^ 2 - c ^ 2 * ∑ l : Fin 3, w l.succ ^ 2 := by
  have hcs := Real.cosh_sq ζ
  fin_cases i <;>
    simp [memberAlong, Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three] <;>
    field_simp <;> ring_nf <;> rw [hcs] <;> ring

/-- II.02.C04, the composite as worded: the composite of two transformations along any two
directions, for one constant, preserves `ω² - c² |k|²`. -/
theorem composite_members_keep_relation (c : ℝ) (hc : c ≠ 0) (i j : Fin 3) (ζ₁ ζ₂ : ℝ)
    (w : Fin 4 → ℝ) :
    (w ᵥ* (memberAlong c i ζ₁ * memberAlong c j ζ₂)) 0 ^ 2
        - c ^ 2 * ∑ l : Fin 3, (w ᵥ* (memberAlong c i ζ₁ * memberAlong c j ζ₂)) l.succ ^ 2
      = w 0 ^ 2 - c ^ 2 * ∑ l : Fin 3, w l.succ ^ 2 := by
  rw [← Matrix.vecMul_vecMul, member_along_keeps_relation c hc j ζ₂,
    member_along_keeps_relation c hc i ζ₁]

end ThreeDirections

section Intervals

/-- The passage from a zero rate to a constant value, used for II.03.T02 (1), II.05.T03,
II.05.T04, II.05.T06 and II.05.T07: a function of the time whose derivative is zero at every time
of an open interval (an open connected set of times) has one value on it. -/
theorem constant_on_interval_of_zero_rate {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : ℝ → G) (s : Set ℝ) (hs : IsOpen s) (hc : IsPreconnected s)
    (hf : ∀ t ∈ s, HasDerivAt f 0 t) : ∀ t ∈ s, ∀ u ∈ s, f t = f u :=
  fun _ ht _ hu => hs.is_const_of_deriv_eq_zero hc
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx).deriv) ht hu

end Intervals

section FreeFall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- II.03.T02, the derivatives of `H = N ε` that give the canonical equations: the gradient of
`H` in the momentum is `N c2 p / ε` and its gradient in the place is `ε ∇N`, so that `ẋ = ∂H/∂p`
and `ṗ = -∂H/∂x` are the equations of the statement. -/
theorem free_fall_hamiltonian_gradients (N : E → ℝ) (g : E) (c2 e0 : ℝ) (x p : E)
    (hN : HasGradientAt N g x) (hpos : 0 < c2 * ‖p‖ ^ 2 + e0 ^ 2) :
    HasGradientAt (fun p' : E => N x * branchEnergy c2 e0 p')
        ((N x * c2 / branchEnergy c2 e0 p) • p) p ∧
      HasGradientAt (fun x' : E => N x' * branchEnergy c2 e0 p) (branchEnergy c2 e0 p • g) x := by
  constructor
  · have h1 : HasFDerivAt (fun p' : E => c2 * ‖p'‖ ^ 2 + e0 ^ 2)
        (c2 • (2 • innerSL ℝ p)) p :=
      (((hasStrictFDerivAt_norm_sq p).hasFDerivAt).const_mul c2).add_const (e0 ^ 2)
    have h2 : HasFDerivAt (fun p' : E => N x * branchEnergy c2 e0 p') _ p :=
      (h1.sqrt hpos.ne').const_mul (N x)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h2.congr_fderiv ?_
    have hs : Real.sqrt (c2 * ‖p‖ ^ 2 + e0 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    ext w
    simp [branchEnergy]
    field_simp
  · have h := hN.hasFDerivAt.mul_const (branchEnergy c2 e0 p)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine h.congr_fderiv ?_
    ext w
    simp

/-- II.03.T02 (1), the passage from the zero rate to a constant value: along a solution of the
canonical equations on an open interval of times, with `N` independent of time, the energy `N ε`
has one value. -/
theorem free_fall_energy_constant_on_interval (N : E → ℝ) (gN : E → E) (c2 e0 : ℝ) (x p : ℝ → E)
    (s : Set ℝ) (hs : IsOpen s) (hc : IsPreconnected s)
    (hN : ∀ t ∈ s, HasGradientAt N (gN (x t)) (x t))
    (hpos : ∀ t ∈ s, 0 < c2 * ‖p t‖ ^ 2 + e0 ^ 2)
    (hx : ∀ t ∈ s, HasDerivAt x ((N (x t) * c2 / branchEnergy c2 e0 (p t)) • p t) t)
    (hp : ∀ t ∈ s, HasDerivAt p (-(branchEnergy c2 e0 (p t) • gN (x t))) t) :
    ∀ t ∈ s, ∀ u ∈ s,
      N (x t) * branchEnergy c2 e0 (p t) = N (x u) * branchEnergy c2 e0 (p u) :=
  constant_on_interval_of_zero_rate (fun t => N (x t) * branchEnergy c2 e0 (p t)) s hs hc
    fun t ht => free_fall_energy_constant N (gN (x t)) c2 e0 x p t (hN t ht) (hpos t ht)
      (hx t ht) (hp t ht)

/-- II.03.T02 (3), for a motion on an interval: if the first canonical equation holds at the
times near `t` and the second at `t`, the rate of place `v = ẋ` has at `t` the derivative `-c2 N
∇N + 2 v (v · ∇N) / N`. -/
theorem free_fall_acceleration_local (N : E → ℝ) (g : E) (c2 e0 : ℝ) (x p : ℝ → E) (t : ℝ)
    (hN : HasGradientAt N g (x t)) (hN0 : N (x t) ≠ 0)
    (hpos : 0 < c2 * ‖p t‖ ^ 2 + e0 ^ 2)
    (hx : ∀ᶠ s in 𝓝 t, HasDerivAt x ((N (x s) * c2 / branchEnergy c2 e0 (p s)) • p s) s)
    (hp : HasDerivAt p (-(branchEnergy c2 e0 (p t) • g)) t) :
    HasDerivAt (deriv x)
      (-((c2 * N (x t)) • g) + (2 * inner ℝ (deriv x t) g / N (x t)) • deriv x t) t := by
  have he := branchEnergy_pos c2 e0 (p t) hpos
  have hxt := hx.self_of_nhds
  have hv : deriv x =ᶠ[𝓝 t] fun s => (N (x s) * c2 / branchEnergy c2 e0 (p s)) • p s :=
    hx.mono fun s h => h.deriv
  have hNx := clock_rate_along_motion N g x _ t hN hxt
  have hε := branchEnergy_rate c2 e0 p _ t hp hpos
  have hφ := ((hNx.mul_const c2).div hε he.ne')
  have h := hφ.smul hp
  refine HasDerivAt.congr_of_eventuallyEq ?_ hv
  rw [hxt.deriv]
  convert h using 1
  simp only [inner_smul_right, inner_smul_left, inner_neg_right, smul_neg, smul_smul,
    RCLike.conj_to_real, Pi.div_apply]
  rw [real_inner_comm g (p t)]
  set e := branchEnergy c2 e0 (p t)
  set S := inner ℝ g (p t)
  set n := N (x t)
  have h1 : n * c2 / e * e = c2 * n := by field_simp
  have h2 : 2 * (n * c2 / e * S) / n * (n * c2 / e)
      = (n * c2 / e * S * c2 * e - n * c2 * (c2 * -(e * S) / e)) / e ^ 2 := by
    field_simp; ring
  rw [h1, h2, add_comm]

/-- II.03.T02 (4), universality, for motions on an interval: two bodies with different rest
readings that obey the canonical equations near a time and have, at that time, the same place and
the same rate of place, have the same acceleration at that time. -/
theorem free_fall_universal_motion_local (N : E → ℝ) (g : E) (c2 e0 e0' : ℝ)
    (x p x' p' : ℝ → E) (t : ℝ)
    (hN : HasGradientAt N g (x t)) (hN0 : N (x t) ≠ 0)
    (hpos : 0 < c2 * ‖p t‖ ^ 2 + e0 ^ 2) (hpos' : 0 < c2 * ‖p' t‖ ^ 2 + e0' ^ 2)
    (hx : ∀ᶠ s in 𝓝 t, HasDerivAt x ((N (x s) * c2 / branchEnergy c2 e0 (p s)) • p s) s)
    (hp : HasDerivAt p (-(branchEnergy c2 e0 (p t) • g)) t)
    (hx' : ∀ᶠ s in 𝓝 t, HasDerivAt x' ((N (x' s) * c2 / branchEnergy c2 e0' (p' s)) • p' s) s)
    (hp' : HasDerivAt p' (-(branchEnergy c2 e0' (p' t) • g)) t)
    (hplace : x' t = x t) (hrate : deriv x' t = deriv x t) :
    deriv (deriv x') t = deriv (deriv x) t := by
  have h1 := free_fall_acceleration_local N g c2 e0 x p t hN hN0 hpos hx hp
  have h2 := free_fall_acceleration_local N g c2 e0' x' p' t (hplace ▸ hN) (hplace ▸ hN0) hpos'
    hx' hp'
  rw [h1.deriv, h2.deriv, hplace, hrate]

end FreeFall

section FreeFallTimeDependent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- II.03.T02, the remark on a clock rate that depends on time: for `N(x, t)` with gradient `∇N`
in the place and derivative `∂ₜN` in the time, along a solution of the canonical equations the
rate of place has the derivative `-c2 N ∇N + (2 (v · ∇N) / N + ∂ₜN / N) v`; statement (3) gains
the term `v ∂ₜ ln N`, which does not contain the rest reading. -/
theorem free_fall_acceleration_time_dependent (N : E × ℝ → ℝ) (g : E) (Nt c2 e0 : ℝ)
    (x p : ℝ → E) (t : ℝ)
    (hN : HasFDerivAt N ((innerSL ℝ g).coprod (Nt • ContinuousLinearMap.id ℝ ℝ)) (x t, t))
    (hN0 : N (x t, t) ≠ 0) (hpos : 0 < c2 * ‖p t‖ ^ 2 + e0 ^ 2)
    (hx : ∀ᶠ s in 𝓝 t, HasDerivAt x ((N (x s, s) * c2 / branchEnergy c2 e0 (p s)) • p s) s)
    (hp : HasDerivAt p (-(branchEnergy c2 e0 (p t) • g)) t) :
    HasDerivAt (deriv x)
      (-((c2 * N (x t, t)) • g)
        + (2 * inner ℝ (deriv x t) g / N (x t, t) + Nt / N (x t, t)) • deriv x t) t := by
  have he := branchEnergy_pos c2 e0 (p t) hpos
  have hxt := hx.self_of_nhds
  have hv : deriv x =ᶠ[𝓝 t] fun s => (N (x s, s) * c2 / branchEnergy c2 e0 (p s)) • p s :=
    hx.mono fun s h => h.deriv
  have hpair : HasDerivAt (fun s => (x s, s))
      ((N (x t, t) * c2 / branchEnergy c2 e0 (p t)) • p t, (1 : ℝ)) t :=
    hxt.prodMk (hasDerivAt_id t)
  have hNx : HasDerivAt (fun s => N (x s, s))
      (inner ℝ g ((N (x t, t) * c2 / branchEnergy c2 e0 (p t)) • p t) + Nt) t := by
    have hN' : HasFDerivAt N ((innerSL ℝ g).coprod (Nt • ContinuousLinearMap.id ℝ ℝ))
        ((fun s => (x s, s)) t) := hN
    refine (HasFDerivAt.comp_hasDerivAt (f := fun s => (x s, s)) t hN' hpair).congr_deriv ?_
    simp [ContinuousLinearMap.coprod_apply, inner_smul_right]
  have hε := branchEnergy_rate c2 e0 p _ t hp hpos
  have hφ := ((hNx.mul_const c2).div hε he.ne')
  have h := hφ.smul hp
  refine HasDerivAt.congr_of_eventuallyEq ?_ hv
  rw [hxt.deriv]
  refine h.congr_deriv ?_
  simp only [inner_smul_right, inner_smul_left, inner_neg_right, smul_neg, smul_smul,
    RCLike.conj_to_real, Pi.div_apply]
  rw [real_inner_comm g (p t)]
  set e := branchEnergy c2 e0 (p t)
  set S := inner ℝ g (p t)
  set n := N (x t, t)
  have h1 : n * c2 / e * e = c2 * n := by field_simp
  have h2 : (2 * (n * c2 / e * S) / n + Nt / n) * (n * c2 / e)
      = ((n * c2 / e * S + Nt) * c2 * e - n * c2 * (c2 * -(e * S) / e)) / e ^ 2 := by
    field_simp; ring
  rw [h1, h2, add_comm]

end FreeFallTimeDependent

section StaticFamily

/-- II.03.C04 (2), the general solution on an interval: on an open interval of positive radii
(for instance `r > 2m`) the solutions of `A''/2 + A'/r = 0` are `C₀ + C₁ / r`, and then `(A r)' =
C₀`, so that `R_ϑϑ = 1 - C₀`. -/
theorem flux_law_general_solution_on_interval (A A' A'' : ℝ → ℝ) (s : Set ℝ)
    (hs : IsOpen s) (hc : IsPreconnected s) (hpos : ∀ r ∈ s, 0 < r)
    (hA : ∀ r ∈ s, HasDerivAt A (A' r) r) (hA' : ∀ r ∈ s, HasDerivAt A' (A'' r) r)
    (hflux : ∀ r ∈ s, A'' r / 2 + A' r / r = 0) :
    ∃ C₀ C₁ : ℝ, ∀ r ∈ s, A r = C₀ + C₁ / r ∧ HasDerivAt (fun x => A x * x) C₀ r := by
  rcases s.eq_empty_or_nonempty with he | ⟨r₀, hr₀⟩
  · exact ⟨0, 0, fun r hr => by simp [he] at hr⟩
  have hr₀0 : r₀ ≠ 0 := (hpos r₀ hr₀).ne'
  have hg : ∀ r ∈ s, HasDerivAt (fun x => x ^ 2 * A' x) 0 r := by
    intro r hr
    have h := (hasDerivAt_pow 2 r).mul (hA' r hr)
    have hr0 : r ≠ 0 := (hpos r hr).ne'
    have hval : ((2 : ℕ) : ℝ) * r ^ (2 - 1) * A' r + r ^ 2 * A'' r = 0 := by
      have e : ((2 : ℕ) : ℝ) * r ^ (2 - 1) * A' r + r ^ 2 * A'' r
          = 2 * r ^ 2 * (A'' r / 2 + A' r / r) := by
        norm_num
        field_simp
        ring
      rw [e, hflux r hr, mul_zero]
    rw [hval] at h
    exact h
  set K := r₀ ^ 2 * A' r₀ with hKdef
  have hK : ∀ r ∈ s, r ^ 2 * A' r = K := fun r hr =>
    constant_on_interval_of_zero_rate (fun x => x ^ 2 * A' x) s hs hc hg r hr r₀ hr₀
  have hh : ∀ r ∈ s, HasDerivAt (fun x => A x + K / x) 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := (hpos r hr).ne'
    have h2 : HasDerivAt (fun x : ℝ => K / x) (-K / r ^ 2) r := by
      have h := ((hasDerivAt_id r).inv hr0).const_mul K
      convert h using 1
      · funext x; simp [div_eq_mul_inv]
      · simp only [id]; ring
    have h := (hA r hr).add h2
    convert h using 1
    have := hK r hr
    field_simp
    linarith
  have hC : ∀ r ∈ s, A r + K / r = A r₀ + K / r₀ := fun r hr =>
    constant_on_interval_of_zero_rate (fun x => A x + K / x) s hs hc hh r hr r₀ hr₀
  refine ⟨A r₀ + K / r₀, -K, fun r hr => ⟨?_, ?_⟩⟩
  · have := hC r hr
    rw [neg_div]; linarith
  · have h := (hA r hr).mul (hasDerivAt_id' r)
    convert h using 1
    have h1 := hC r hr
    have h2 := hK r hr
    have hr0 : r ≠ 0 := (hpos r hr).ne'
    have e : A' r * r = K / r := by field_simp; linarith
    rw [e]; linarith

/-- II.03.C04 (3), as worded on the exterior region: a solution of the flux law on the radii `r >
a`, with `a ≥ 0`, that tends to one at infinity is `A = 1 - 2m / r` there, for one constant `m`. -/
theorem flux_profile_on_exterior (A A' A'' : ℝ → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hA : ∀ r, a < r → HasDerivAt A (A' r) r) (hA' : ∀ r, a < r → HasDerivAt A' (A'' r) r)
    (hflux : ∀ r, a < r → A'' r / 2 + A' r / r = 0)
    (hlim : Tendsto A atTop (𝓝 1)) :
    ∃ m : ℝ, ∀ r, a < r → A r = 1 - 2 * m / r := by
  obtain ⟨C₀, C₁, h⟩ := flux_law_general_solution_on_interval A A' A'' (Set.Ioi a) isOpen_Ioi
    isPreconnected_Ioi (fun r hr => lt_of_le_of_lt ha hr) hA hA' hflux
  have hev : A =ᶠ[atTop] fun r => C₀ + C₁ / r :=
    (eventually_gt_atTop a).mono fun r hr => (h r hr).1
  have hC₀ : C₀ = 1 := flux_profile_normalized C₀ C₁ (hlim.congr' hev)
  refine ⟨-C₁ / 2, fun r hr => ?_⟩
  rw [(h r hr).1, hC₀]
  ring

end StaticFamily

section Mechanics

open AbstractPhysics.Unification.FurtherStatements

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- II.05.T01, the derivatives of `H`, for bodies with different masses: for `H(q, p) = Σ_a
|p_a|² / 2m_a + V(q)` the derivative in the momenta is `w ↦ Σ_a (p_a / m_a) · w_a` and the
derivative in the configuration is that of `V`; the added term of `H` does not change the
derivative in the other variable. So `q̇_a = ∂H/∂p_a`, `ṗ_a = -∂H/∂q_a` read `q̇_a = p_a / m_a`,
`ṗ_a = -∇_a V`. -/
theorem hamiltonian_partial_derivatives [CompleteSpace E] {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (V : (ι → E) → ℝ) (V' : (ι → E) →L[ℝ] ℝ) (q p : ι → E)
    (hV : HasFDerivAt V V' q) :
    HasFDerivAt (fun p' : ι → E => ∑ a, ‖p' a‖ ^ 2 / (2 * m a) + V q)
        (∑ a, (innerSL ℝ ((1 / m a) • p a)).comp (ContinuousLinearMap.proj a)) p ∧
      HasFDerivAt (fun q' : ι → E => ∑ a, ‖p a‖ ^ 2 / (2 * m a) + V q') V' q := by
  constructor
  · refine HasFDerivAt.add_const (V q) ?_
    refine HasFDerivAt.fun_sum fun a _ => ?_
    have h1 := (kinetic_energy_gradient (m a) (p a)).hasFDerivAt
    have h2 : HasFDerivAt (fun p' : ι → E => p' a) (ContinuousLinearMap.proj a) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => E) a).hasFDerivAt
    exact h1.comp p h2
  · exact hV.const_add _

/-- II.05.T01, for bodies with different masses and histories on an open set of times: the
histories satisfy `q̇_a = p_a / m_a`, `ṗ_a = -∇_a V(q)` there exactly when `p_a = m_a q̇_a` and
`m_a q̈_a = -∇_a V(q)` there. The field `G a` stands for `∇_a V`. -/
theorem canonical_iff_newton_on_interval {ι : Type*} (m : ι → ℝ) (hm : ∀ a, m a ≠ 0)
    (G : ι → (ι → E) → E) (q p : ι → ℝ → E) (s : Set ℝ) (hs : IsOpen s) :
    (∀ t ∈ s, ∀ a, HasDerivAt (q a) ((1 / m a) • p a t) t ∧
        HasDerivAt (p a) (-(G a fun b => q b t)) t) ↔
      (∀ t ∈ s, ∀ a, DifferentiableAt ℝ (q a) t) ∧ (∀ t ∈ s, ∀ a, p a t = m a • deriv (q a) t) ∧
        ∀ t ∈ s, ∀ a, HasDerivAt (fun u => m a • deriv (q a) u) (-(G a fun b => q b t)) t := by
  constructor
  · intro h
    have hp : ∀ t ∈ s, ∀ a, p a t = m a • deriv (q a) t := fun t ht a => by
      rw [(h t ht a).1.deriv, smul_smul, mul_one_div_cancel (hm a), one_smul]
    refine ⟨fun t ht a => (h t ht a).1.differentiableAt, hp, fun t ht a => ?_⟩
    have e : (fun u => m a • deriv (q a) u) =ᶠ[𝓝 t] p a :=
      (hs.eventually_mem ht).mono fun u hu => (hp u hu a).symm
    exact (h t ht a).2.congr_of_eventuallyEq e
  · rintro ⟨hd, hp, hN⟩ t ht a
    have e : p a =ᶠ[𝓝 t] fun u => m a • deriv (q a) u :=
      (hs.eventually_mem ht).mono fun u hu => hp u hu a
    refine ⟨?_, (hN t ht a).congr_of_eventuallyEq e⟩
    have h := (hd t ht a).hasDerivAt
    rw [hp t ht a, smul_smul, one_div_mul_cancel (hm a), one_smul]; exact h

/-- II.05.T03, for a solution that exists on an interval only: along a solution of `m q̈ = -∇V(q)`
on an open interval of times, `T + V` has one value. -/
theorem newtonian_energy_constant_on_interval [CompleteSpace E] (m : ℝ) (V : E → ℝ) (gV : E → E)
    (q v a : ℝ → E) (s : Set ℝ) (hs : IsOpen s) (hc : IsPreconnected s)
    (hV : ∀ t ∈ s, HasGradientAt V (gV (q t)) (q t))
    (hq : ∀ t ∈ s, HasDerivAt q (v t) t) (hv : ∀ t ∈ s, HasDerivAt v (a t) t)
    (hN : ∀ t ∈ s, m • a t = -(gV (q t))) :
    ∀ t ∈ s, ∀ u ∈ s, m / 2 * ‖v t‖ ^ 2 + V (q t) = m / 2 * ‖v u‖ ^ 2 + V (q u) := by
  refine constant_on_interval_of_zero_rate (fun t => m / 2 * ‖v t‖ ^ 2 + V (q t)) s hs hc ?_
  intro t ht
  have h1 := kinetic_energy_rate m v (a t) t (hv t ht)
  have h2 : HasDerivAt (fun u => V (q u)) (inner ℝ (gV (q t)) (v t)) t := by
    have h := (hV t ht).hasFDerivAt.comp_hasDerivAt t (hq t ht)
    rw [InnerProductSpace.toDual_apply_apply] at h
    exact h
  have h := h1.add h2
  convert h using 1
  rw [hN t ht, inner_neg_left]; ring

/-- II.05.T03, for bodies with different masses and a solution on an interval: along a solution of
`m_a q̈_a = -∇_a V(q)` on an open interval of times, `Σ_a m_a |q̇_a|² / 2 + V(q)` has one value.
The derivative of `V` is written `w ↦ Σ_a (∇_a V) · w_a`. -/
theorem newtonian_energy_constant_masses [CompleteSpace E] {ι : Type*} [Fintype ι]
    (m : ι → ℝ) (V : (ι → E) → ℝ) (gV : ι → (ι → E) → E)
    (q v a : ι → ℝ → E) (s : Set ℝ) (hs : IsOpen s) (hc : IsPreconnected s)
    (hV : ∀ t ∈ s, HasFDerivAt V
      (∑ b, (innerSL ℝ (gV b fun c => q c t)).comp (ContinuousLinearMap.proj b)) fun c => q c t)
    (hq : ∀ t ∈ s, ∀ b, HasDerivAt (q b) (v b t) t)
    (hv : ∀ t ∈ s, ∀ b, HasDerivAt (v b) (a b t) t)
    (hN : ∀ t ∈ s, ∀ b, m b • a b t = -(gV b fun c => q c t)) :
    ∀ t ∈ s, ∀ u ∈ s,
      ∑ b, m b / 2 * ‖v b t‖ ^ 2 + V (fun c => q c t)
        = ∑ b, m b / 2 * ‖v b u‖ ^ 2 + V (fun c => q c u) := by
  refine constant_on_interval_of_zero_rate
    (fun t => ∑ b, m b / 2 * ‖v b t‖ ^ 2 + V (fun c => q c t)) s hs hc ?_
  intro t ht
  have h1 : HasDerivAt (fun u => ∑ b, m b / 2 * ‖v b u‖ ^ 2)
      (∑ b, inner ℝ (m b • a b t) (v b t)) t :=
    HasDerivAt.fun_sum fun b _ => kinetic_energy_rate (m b) (v b) (a b t) t (hv t ht b)
  have hqv : HasDerivAt (fun u => (fun c => q c u)) (fun c => v c t) t :=
    hasDerivAt_pi.mpr fun c => hq t ht c
  have h2 := (hV t ht).comp_hasDerivAt t hqv
  have h : HasDerivAt (fun t => ∑ b, m b / 2 * ‖v b t‖ ^ 2 + V (fun c => q c t)) _ t :=
    h1.add h2
  refine h.congr_deriv ?_
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [hN t ht b, inner_neg_left]; ring

/-- II.05.T04 (1), as worded, with explicit dependence on time and solutions on intervals: when a
solution passes through every point at every time (on some open set of times), an observable `F(q,
p, t)` has one value along every solution on every open interval exactly when `∂ₜF + {F, H} = 0`
everywhere. The Hamiltonian may depend on time; without dependence of `F` on time the condition is
`{F, H} = 0`. -/
theorem conserved_iff_bracket_zero_time_dependent (F : E × E × ℝ → ℝ)
    (Fq Fp : E × E × ℝ → E) (Ft : E × E × ℝ → ℝ) (Hq Hp : E × E × ℝ → E)
    (hF : ∀ z, HasFDerivAt F ((innerSL ℝ (Fq z)).coprod ((innerSL ℝ (Fp z)).coprod
      (Ft z • ContinuousLinearMap.id ℝ ℝ))) z)
    (hsol : ∀ (z : E × E) (t₀ : ℝ), ∃ (s : Set ℝ) (q p : ℝ → E), IsOpen s ∧ t₀ ∈ s ∧
      (q t₀, p t₀) = z ∧
      ∀ t ∈ s, HasDerivAt q (Hp (q t, p t, t)) t ∧ HasDerivAt p (-(Hq (q t, p t, t))) t) :
    (∀ (s : Set ℝ) (q p : ℝ → E), IsOpen s → IsPreconnected s →
        (∀ t ∈ s, HasDerivAt q (Hp (q t, p t, t)) t ∧ HasDerivAt p (-(Hq (q t, p t, t))) t) →
        ∀ t ∈ s, ∀ u ∈ s, F (q t, p t, t) = F (q u, p u, u)) ↔
      ∀ z, Ft z + (inner ℝ (Fq z) (Hp z) - inner ℝ (Fp z) (Hq z)) = 0 := by
  constructor
  · rintro h ⟨x, y, t₀⟩
    obtain ⟨s, q, p, hs, ht₀, hz, hqp⟩ := hsol (x, y) t₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs t₀ ht₀
    have hconst := h (Metric.ball t₀ ε) q p Metric.isOpen_ball
      (convex_ball t₀ ε).isPreconnected (fun t ht => hqp t (hball ht))
    have hd := rate_along_solution F _ _ _ q p _ _ t₀ (hF (q t₀, p t₀, t₀)) (hqp t₀ ht₀).1
      (hqp t₀ ht₀).2
    have hev : (fun u => F (q u, p u, u)) =ᶠ[𝓝 t₀] fun _ => F (q t₀, p t₀, t₀) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ hε) fun u hu =>
        hconst u hu t₀ (Metric.mem_ball_self hε)
    have h0 : HasDerivAt (fun u => F (q u, p u, u)) 0 t₀ :=
      (hasDerivAt_const t₀ (F (q t₀, p t₀, t₀))).congr_of_eventuallyEq hev
    have hq0 : q t₀ = x := congrArg Prod.fst hz
    have hp0 : p t₀ = y := congrArg Prod.snd hz
    have := hd.unique h0
    rw [hq0, hp0] at this
    exact this
  · intro h s q p hs hc hqp
    refine constant_on_interval_of_zero_rate (fun t => F (q t, p t, t)) s hs hc ?_
    intro t ht
    have hd := rate_along_solution F _ _ _ q p _ _ t (hF (q t, p t, t)) (hqp t ht).1 (hqp t ht).2
    rw [h (q t, p t, t)] at hd
    exact hd

omit [InnerProductSpace ℝ E] in
/-- II.05.T04 (3): a function of the differences of the places is unchanged by a common
translation of all places. -/
theorem function_of_differences_translation_invariant {ι : Type*}
    (U : (ι × ι → E) → ℝ) (c : E) (y : ι → E) :
    U (fun ab : ι × ι => (y ab.1 + c) - (y ab.2 + c)) = U (fun ab : ι × ι => y ab.1 - y ab.2) := by
  congr 1
  funext ab
  abel

/-- II.05.T04 (3), as worded: for bodies whose potential depends only on the differences of the
places, with `ṗ_a = -∇_a V` on an open interval of times, the total momentum has one value. The
forces `F_a = -∇_a V` are given by the derivative of `V`. -/
theorem total_momentum_constant {ι : Type*} [Fintype ι]
    (U : (ι × ι → E) → ℝ) (V' : (ι → E) → (ι → E) →L[ℝ] ℝ) (F : ι → (ι → E) → E)
    (x p : ι → ℝ → E) (s : Set ℝ) (hs : IsOpen s) (hc : IsPreconnected s)
    (hV : ∀ t ∈ s, HasFDerivAt (fun y : ι → E => U (fun ab : ι × ι => y ab.1 - y ab.2))
      (V' fun a => x a t) fun a => x a t)
    (hF : ∀ t ∈ s, ∀ w : ι → E,
      V' (fun a => x a t) w = -∑ a, inner ℝ (F a fun b => x b t) (w a))
    (hp : ∀ t ∈ s, ∀ a, HasDerivAt (p a) (F a fun b => x b t) t) :
    ∀ t ∈ s, ∀ u ∈ s, ∑ a, p a t = ∑ a, p a u := by
  refine constant_on_interval_of_zero_rate (fun t => ∑ a, p a t) s hs hc ?_
  intro t ht
  have h := total_momentum_rate (fun y : ι → E => U (fun ab : ι × ι => y ab.1 - y ab.2))
    (V' fun a => x a t) (fun a => x a t) (fun a => F a fun b => x b t) (fun _ => 0) p t
    (hV t ht) (fun c y => function_of_differences_translation_invariant U c y) (hF t ht)
    (fun a => by simpa using hp t ht a)
  simpa using h

/-- II.05.X01, that the force has no potential: for the force `-∇V - γ q̇` with `γ > 0` there is no
function `U` of the configuration whose difference gives the work along every history. -/
theorem damped_force_has_no_potential [CompleteSpace E] [Nontrivial E] (γ : ℝ) (hγ : 0 < γ)
    (V : E → ℝ) (gV : E → E) (hV : ∀ x, HasGradientAt V (gV x) x) (hgV : Continuous gV) :
    ¬ ∃ U : E → ℝ, ∀ (q v : ℝ → E) (t₀ t₁ : ℝ), (∀ t, HasDerivAt q (v t) t) → Continuous v →
      ∫ t in t₀..t₁, inner ℝ (-(gV (q t)) - γ • v t) (v t) = U (q t₀) - U (q t₁) := by
  rintro ⟨U, hU⟩
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hq : ∀ t : ℝ, HasDerivAt (fun u : ℝ => Real.sin u • e) (Real.cos t • e) t :=
    fun t => (Real.hasDerivAt_sin t).smul_const e
  have hv : Continuous fun t : ℝ => Real.cos t • e := by fun_prop
  have hneg := damped_work_closed_history γ hγ V gV (fun u : ℝ => Real.sin u • e)
    (fun t : ℝ => Real.cos t • e) 0 Real.pi Real.pi_pos hV hgV hq hv (by simp)
    ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, by simpa using he⟩
  have h := hU (fun u : ℝ => Real.sin u • e) (fun t : ℝ => Real.cos t • e) 0 Real.pi hq hv
  rw [h] at hneg
  simp at hneg

end Mechanics

section EquationOfMotionModel

open Polynomial
open AbstractPhysics.ClassicalPhysics.Mechanics

/-- II.05.P02, that the two actions are distinct for every force: on the histories `ℚ[t]`, the
action `q ↦ m q̈` with `m ≠ 0` and the constant action `q ↦ f` are different maps; for `f ≠ 0`
they differ on `q = 0`, for `f = 0` on `q = t²`. -/
theorem newton_actions_distinct (m f : ℚ) (hm : m ≠ 0) : newtonA m ≠ newtonB f := by
  intro h
  by_cases hf : f = 0
  · have h2 := congrArg (Polynomial.eval 0) (congrFun h (X ^ 2))
    simp [newtonA, newtonB, hf] at h2
    exact hm h2
  · exact newton_nonsolution m f hf (congrFun h 0)

end EquationOfMotionModel

section Frames

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- II.05.T06, that `Ẇ` is skew: the rate of a family of skew matrices is skew. -/
theorem skew_family_rate_skew (W : ℝ → Matrix n n ℝ) (W' : Matrix n n ℝ) (t : ℝ)
    (hskew : ∀ s, (W s)ᵀ = -W s)
    (hW : ∀ i j, HasDerivAt (fun u => W u i j) (W' i j) t) : W'ᵀ = -W' := by
  ext i j
  have h1 := hW j i
  have h2 := (hW i j).neg
  have e : (fun u => W u j i) = fun u => -W u i j := by
    funext u
    have := congrFun (congrFun (hskew u) i) j
    simpa using this
  rw [e] at h1
  exact h1.unique h2

omit [DecidableEq n] in
/-- II.05.T06, that `W²` is symmetric: the square of a skew matrix is symmetric. -/
theorem skew_square_symmetric (W : Matrix n n ℝ) (hskew : Wᵀ = -W) : (W * W)ᵀ = W * W := by
  rw [Matrix.transpose_mul, hskew]; simp

omit [DecidableEq n] in
/-- II.05.T06, the second rate for a frame on an interval: if `Ḟ = W F` holds at the times near
`t`, then `F̈ = (Ẇ + W²) F` at `t`. -/
theorem frame_second_rate_local (F W : ℝ → Matrix n n ℝ) (W' : Matrix n n ℝ) (t : ℝ)
    (hF : ∀ᶠ s in 𝓝 t, ∀ i j, HasDerivAt (fun u => F u i j) ((W s * F s) i j) s)
    (hW : ∀ i j, HasDerivAt (fun u => W u i j) (W' i j) t) (i j : n) :
    HasDerivAt (fun s => deriv (fun u => F u i j) s) (((W' + W t * W t) * F t) i j) t := by
  have hFt := hF.self_of_nhds
  have h := hasDerivAt_matrix_mul W F W' (W t * F t) t hW hFt i j
  have e : (fun s => deriv (fun u => F u i j) s) =ᶠ[𝓝 t] fun s => (W s * F s) i j :=
    hF.mono fun s hs => (hs i j).deriv
  refine (h.congr_of_eventuallyEq e).congr_deriv ?_
  rw [Matrix.add_mul, Matrix.mul_assoc]

omit [DecidableEq n] in
/-- II.05.T06, constant lengths from the vanishing rate: for a frame with `Ḟ = W F` on an open
interval of times and `W` skew, `FᵀF` has one value. -/
theorem frame_lengths_constant (F W : ℝ → Matrix n n ℝ) (s : Set ℝ) (hs : IsOpen s)
    (hc : IsPreconnected s)
    (hF : ∀ t ∈ s, ∀ i j, HasDerivAt (fun u => F u i j) ((W t * F t) i j) t)
    (hskew : ∀ t ∈ s, (W t)ᵀ = -W t) :
    ∀ t ∈ s, ∀ u ∈ s, (F t)ᵀ * F t = (F u)ᵀ * F u := by
  intro t ht u hu
  ext i j
  refine constant_on_interval_of_zero_rate (fun τ => ((F τ)ᵀ * F τ) i j) s hs hc ?_ t ht u hu
  intro τ hτ
  have h := frame_metric_rate F (W τ) τ (hF τ hτ) i j
  refine h.congr_deriv ?_
  rw [hskew τ hτ]; simp

end Frames

section Turning

open AbstractPhysics.AbstractStructure.Action

/-- II.05.T06: `ω × (ω × v) = (ω · v) ω - |ω|² v`. -/
theorem turning_triple_product (ω v : Fin 3 → ℝ) :
    ω ⨯₃ (ω ⨯₃ v) = (ω ⬝ᵥ v) • ω - (ω ⬝ᵥ ω) • v := by
  ext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- II.05.T06, the multiplicity of the second eigenvalue: for `ω ≠ 0` and `W v = ω × v`, the
eigenvalue `-|ω|²` of `W²` has an eigenspace of dimension two (the vectors perpendicular to
`ω`). -/
theorem turning_square_eigenvalue_double (ω : Fin 3 → ℝ) (hω : ω ≠ 0) :
    Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toLin' (crossMat ω * crossMat ω)) (-(ω ⬝ᵥ ω))) = 2 := by
  let φ : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := ∑ i, ω i • (LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
  have hφ : ∀ v, φ v = ω ⬝ᵥ v := by
    intro v
    simp [φ, dotProduct, LinearMap.sum_apply]
  have hω2 : ω ⬝ᵥ ω ≠ 0 := fun h => hω (dotProduct_self_eq_zero.mp h)
  have heq : Module.End.eigenspace (Matrix.toLin' (crossMat ω * crossMat ω)) (-(ω ⬝ᵥ ω))
      = LinearMap.ker φ := by
    ext v
    rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker, hφ, Matrix.toLin'_apply,
      ← Matrix.mulVec_mulVec, crossMat_mulVec, crossMat_mulVec, turning_triple_product]
    constructor
    · intro h
      have h' : (ω ⬝ᵥ v) • ω = 0 := by
        have : (ω ⬝ᵥ v) • ω - (ω ⬝ᵥ ω) • v + (ω ⬝ᵥ ω) • v = 0 := by rw [h]; simp
        simpa using this
      exact (smul_eq_zero.mp h').resolve_right hω
    · intro h
      rw [h]; simp
  have hsurj : Function.Surjective φ := by
    intro y
    refine ⟨(y / (ω ⬝ᵥ ω)) • ω, ?_⟩
    rw [hφ, dotProduct_smul, smul_eq_mul]
    field_simp
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrank
  rw [heq]
  have h3 : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  omega

/-- II.05.T07, the passage from the zero rate to a constant value: along a solution of `L̇ = L ×
ω`, `L = I ω`, on an open interval of times, `|L|²` and `ω · I ω` each have one value. -/
theorem rigid_body_constants_on_interval (I : Matrix (Fin 3) (Fin 3) ℝ) (hI : Iᵀ = I)
    (ω ω' : ℝ → Fin 3 → ℝ) (s : Set ℝ) (hs : IsOpen s) (hc : IsPreconnected s)
    (hω : ∀ t ∈ s, HasDerivAt ω (ω' t) t)
    (heq : ∀ t ∈ s, I *ᵥ ω' t = (I *ᵥ ω t) ⨯₃ ω t) :
    ∀ t ∈ s, ∀ u ∈ s, (I *ᵥ ω t) ⬝ᵥ (I *ᵥ ω t) = (I *ᵥ ω u) ⬝ᵥ (I *ᵥ ω u) ∧
      ω t ⬝ᵥ (I *ᵥ ω t) = ω u ⬝ᵥ (I *ᵥ ω u) := by
  intro t ht u hu
  exact ⟨constant_on_interval_of_zero_rate (fun τ => (I *ᵥ ω τ) ⬝ᵥ (I *ᵥ ω τ)) s hs hc
      (fun τ hτ => (rigid_body_constants I hI ω (ω' τ) τ (hω τ hτ) (heq τ hτ)).1) t ht u hu,
    constant_on_interval_of_zero_rate (fun τ => ω τ ⬝ᵥ (I *ᵥ ω τ)) s hs hc
      (fun τ hτ => (rigid_body_constants I hI ω (ω' τ) τ (hω τ hτ) (heq τ hτ)).2) t ht u hu⟩

end Turning

section AngularMomentum

open AbstractPhysics.AbstractStructure.Action

/-- II.05.T04 (4): the rotation by the angle `s` about the coordinate axis `k`. -/
noncomputable def axisRotation (k : Fin 3) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if k = 0 then !![1, 0, 0; 0, Real.cos s, -Real.sin s; 0, Real.sin s, Real.cos s]
  else if k = 1 then !![Real.cos s, 0, Real.sin s; 0, 1, 0; -Real.sin s, 0, Real.cos s]
  else !![Real.cos s, -Real.sin s, 0; Real.sin s, Real.cos s, 0; 0, 0, 1]

/-- II.05.T04 (4): a rotation about a coordinate axis keeps the scalar products. -/
theorem axisRotation_orthogonal (k : Fin 3) (s : ℝ) :
    (axisRotation k s)ᵀ * axisRotation k s = 1 := by
  have h1 := Real.cos_sq_add_sin_sq s
  have h2 := Real.sin_sq_add_cos_sq s
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [axisRotation, Matrix.mul_apply, Fin.sum_univ_three] <;>
    linarith

/-- II.05.T04 (4): at the angle zero the rotation is the identity. -/
theorem axisRotation_zero (k : Fin 3) : axisRotation k 0 = 1 := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [axisRotation]

/-- II.05.T04 (4): the rate of the rotation about the axis `k` at the angle zero is the matrix of
`v ↦ e_k × v`. -/
theorem axisRotation_rate (k i j : Fin 3) :
    HasDerivAt (fun s => axisRotation k s i j) (crossMat (Pi.single k (1 : ℝ)) i j) 0 := by
  have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
  have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
  have hn : HasDerivAt (fun s => -Real.sin s) (-1) 0 := hs.neg
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [axisRotation, crossMat] <;>
    first
      | exact hasDerivAt_const _ _
      | exact hc
      | exact hs
      | exact hn

/-- II.05.T04 (4): a function of the squared distances of the places is unchanged by a common
rotation of all places (by every matrix that keeps the scalar products). -/
theorem function_of_distances_rotation_invariant {ι : Type*}
    (U : (ι × ι → ℝ) → ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : Rᵀ * R = 1)
    (y : ι → Fin 3 → ℝ) :
    U (fun ab : ι × ι => (R *ᵥ y ab.1 - R *ᵥ y ab.2) ⬝ᵥ (R *ᵥ y ab.1 - R *ᵥ y ab.2))
      = U (fun ab : ι × ι => (y ab.1 - y ab.2) ⬝ᵥ (y ab.1 - y ab.2)) := by
  congr 1
  funext ab
  rw [← Matrix.mulVec_sub, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, hR, Matrix.one_mulVec]

/-- II.05.T04 (4), the derivative of the invariance: if `V` is unchanged by every common rotation
of all places, the moments of the forces `F_a = -∇_a V` sum to zero, `Σ_a x_a × F_a = 0`. -/
theorem rotation_invariant_moments_sum_zero {ι : Type*} [Fintype ι]
    (V : (ι → Fin 3 → ℝ) → ℝ) (V' : (ι → Fin 3 → ℝ) →L[ℝ] ℝ) (x F : ι → Fin 3 → ℝ)
    (hV : HasFDerivAt V V' x)
    (hinv : ∀ R : Matrix (Fin 3) (Fin 3) ℝ, Rᵀ * R = 1 →
      ∀ y : ι → Fin 3 → ℝ, V (fun a => R *ᵥ y a) = V y)
    (hF : ∀ w : ι → Fin 3 → ℝ, V' w = -∑ a, F a ⬝ᵥ w a) :
    ∑ a, x a ⨯₃ F a = 0 := by
  ext k
  have hcurve : HasDerivAt (fun s : ℝ => fun a => axisRotation k s *ᵥ x a)
      (fun a => crossMat (Pi.single k (1 : ℝ)) *ᵥ x a) 0 := by
    refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun j _ => (axisRotation_rate k i j).mul_const (x a j)
  have h0 : (fun a => axisRotation k 0 *ᵥ x a) = x := by
    funext a; rw [axisRotation_zero, Matrix.one_mulVec]
  have hV0 : HasFDerivAt V V' ((fun s : ℝ => fun a => axisRotation k s *ᵥ x a) 0) := by
    show HasFDerivAt V V' (fun a => axisRotation k 0 *ᵥ x a)
    rw [h0]; exact hV
  have hd := hV0.comp_hasDerivAt (0 : ℝ) hcurve
  have hconst : (V ∘ fun s : ℝ => fun a => axisRotation k s *ᵥ x a) = fun _ => V x := by
    funext s
    exact hinv (axisRotation k s) (axisRotation_orthogonal k s) x
  rw [hconst] at hd
  have hz := hd.unique (hasDerivAt_const (0 : ℝ) (V x))
  rw [hF] at hz
  have key : ∀ a, F a ⬝ᵥ (crossMat (Pi.single k (1 : ℝ)) *ᵥ x a) = (x a ⨯₃ F a) k := by
    intro a
    rw [crossMat_mulVec]
    fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  simp only [key] at hz
  rw [Finset.sum_apply, Pi.zero_apply]
  linarith [hz]

/-- II.05.T04 (4): the rate of a vector product of two histories. -/
theorem hasDerivAt_cross (u w : ℝ → Fin 3 → ℝ) (u' w' : Fin 3 → ℝ) (t : ℝ)
    (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => u s ⨯₃ w s) (u' ⨯₃ w t + u t ⨯₃ w') t := by
  have hu' := hasDerivAt_pi.mp hu
  have hw' := hasDerivAt_pi.mp hw
  refine hasDerivAt_pi.mpr fun i => ?_
  fin_cases i
  · have h := ((hu' 1).mul (hw' 2)).sub ((hu' 2).mul (hw' 1))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [cross_apply]; ring
    · simp [cross_apply]
  · have h := ((hu' 2).mul (hw' 0)).sub ((hu' 0).mul (hw' 2))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [cross_apply]; ring
    · simp [cross_apply]
  · have h := ((hu' 0).mul (hw' 1)).sub ((hu' 1).mul (hw' 0))
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp [cross_apply]; ring
    · simp [cross_apply]

/-- II.05.T04 (4), as worded: for bodies with `ẋ_a = p_a / m_a` and `ṗ_a = -∇_a V` on an open
interval of times, with `V` a function of the distances of the places, the angular momentum `Σ_a
x_a × p_a` has one value. The forces `F_a = -∇_a V` are given by the derivative of `V`. -/
theorem angular_momentum_constant {ι : Type*} [Fintype ι] (m : ι → ℝ)
    (U : (ι × ι → ℝ) → ℝ) (V' : (ι → Fin 3 → ℝ) → (ι → Fin 3 → ℝ) →L[ℝ] ℝ)
    (F : ι → (ι → Fin 3 → ℝ) → Fin 3 → ℝ)
    (x p : ι → ℝ → Fin 3 → ℝ) (s : Set ℝ) (hs : IsOpen s) (hc : IsPreconnected s)
    (hV : ∀ t ∈ s, HasFDerivAt
      (fun y : ι → Fin 3 → ℝ => U (fun ab : ι × ι => (y ab.1 - y ab.2) ⬝ᵥ (y ab.1 - y ab.2)))
      (V' fun a => x a t) fun a => x a t)
    (hF : ∀ t ∈ s, ∀ w : ι → Fin 3 → ℝ,
      V' (fun a => x a t) w = -∑ a, F a (fun b => x b t) ⬝ᵥ w a)
    (hx : ∀ t ∈ s, ∀ a, HasDerivAt (x a) ((1 / m a) • p a t) t)
    (hp : ∀ t ∈ s, ∀ a, HasDerivAt (p a) (F a fun b => x b t) t) :
    ∀ t ∈ s, ∀ u ∈ s, ∑ a, x a t ⨯₃ p a t = ∑ a, x a u ⨯₃ p a u := by
  refine constant_on_interval_of_zero_rate (fun t => ∑ a, x a t ⨯₃ p a t) s hs hc ?_
  intro t ht
  have h : HasDerivAt (fun τ => ∑ a, x a τ ⨯₃ p a τ)
      (∑ a, (((1 / m a) • p a t) ⨯₃ p a t + x a t ⨯₃ F a fun b => x b t)) t :=
    HasDerivAt.fun_sum fun a _ => hasDerivAt_cross (x a) (p a) _ _ t (hx t ht a) (hp t ht a)
  refine h.congr_deriv ?_
  have hmom := rotation_invariant_moments_sum_zero
    (fun y : ι → Fin 3 → ℝ => U (fun ab : ι × ι => (y ab.1 - y ab.2) ⬝ᵥ (y ab.1 - y ab.2)))
    (V' fun a => x a t) (fun a => x a t) (fun a => F a fun b => x b t) (hV t ht)
    (fun R hR y => function_of_distances_rotation_invariant U R hR y) (hF t ht)
  rw [Finset.sum_add_distrib, hmom, add_zero]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [LinearMap.map_smul₂, cross_self, smul_zero]

end AngularMomentum

section Fields

/-- Chapter 4: the side conditions of differentiability of the fields. -/
local macro "field_side'" : tactic =>
  `(tactic| (intros; apply_rules [Differentiable.fun_add, Differentiable.fun_sub,
      Differentiable.fun_neg, Differentiable.const_mul, Differentiable.mul, pd_differentiable,
      pd_contDiff_one, pd_contDiff_two, ContDiff.add, ContDiff.sub, ContDiff.neg, ContDiff.mul,
      contDiff_const]))

/-- Chapter 4: carries the partial derivatives through sums, differences and constant factors. -/
local macro "field_linear'" : tactic =>
  `(tactic| simp (disch := field_side') only [pd_add, pd_sub, pd_const_mul, pd_neg])

/-- II.06.T01, with the regularity of the paper: if `X = ∂ₜa + ∇ψ` and `Y = ∇ × a` are of class
`C²` (so that the derivatives in time and in space commute on `X` and the divergence of `∇ × Y`
vanishes) and `M` is of class `C²`, the two sourced equations with `J_eff = C + ∇ × M` give `∂ₜρ +
∇ · C = 0`. No regularity of `a` and `ψ` beyond this is assumed. -/
theorem continuity_of_sources_class_two (ρs H γ : ℝ) (hγ : γ ≠ 0)
    (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ)
    (hX : ∀ i, ContDiff ℝ 2 (generatorX a ψ i)) (hY : ∀ i, ContDiff ℝ 2 (fieldCurl a i))
    (ρ : SpaceTime → ℝ) (C M : Fin 3 → SpaceTime → ℝ) (hM : ∀ i, ContDiff ℝ 2 (M i))
    (h1 : ∀ x, -ρs * fieldDiv (generatorX a ψ) x = γ * ρ x)
    (h2 : ∀ i x, ρs * dTime (generatorX a ψ i) x + H * fieldCurl (fieldCurl a) i x
      = γ * (C i x + fieldCurl M i x)) (x : SpaceTime) :
    dTime ρ x + fieldDiv C x = 0 := by
  have hYY := fun i => (fieldCurl_contDiff_one (fieldCurl a) hY i).differentiable (by norm_num)
  have hMM := fun i => (fieldCurl_contDiff_one M hM i).differentiable (by norm_num)
  have hρ : ρ = fun y => (-ρs / γ) * fieldDiv (generatorX a ψ) y := by
    funext y; have := h1 y; field_simp; linarith
  have hC : ∀ i, C i = fun y => (ρs / γ) * dTime (generatorX a ψ i) y
      + (H / γ) * fieldCurl (fieldCurl a) i y - fieldCurl M i y := by
    intro i; funext y; have := h2 i y; field_simp; linarith
  have d1 := fieldDiv_fieldCurl (fieldCurl a) hY x
  have d2 := fieldDiv_fieldCurl M hM x
  rw [hρ]
  simp only [fieldDiv_def, hC, dSpace, dTime] at d1 d2 ⊢
  field_linear'
  rw [pd_comm (Fin.succ 0) 0 (hX 0), pd_comm (Fin.succ 1) 0 (hX 1),
    pd_comm (Fin.succ 2) 0 (hX 2)]
  linear_combination (H / γ) * d1 - d2

/-- II.06.C02, the wave equations as worded, for fields of class `C²`: fields `E`, `B` of class
`C²` that satisfy the four equations of II.06.C01 without sources, with the coefficient `ε_s κ`,
satisfy `∇² E - ε_s κ ∂ₜ² E = 0` and `∇² B - ε_s κ ∂ₜ² B = 0`. -/
theorem wave_equations_of_maxwell_form (εκ : ℝ) (E B : Fin 3 → SpaceTime → ℝ)
    (hE : ∀ i, ContDiff ℝ 2 (E i)) (hB : ∀ i, ContDiff ℝ 2 (B i))
    (h1 : ∀ x, fieldDiv E x = 0) (h2 : ∀ x, fieldDiv B x = 0)
    (h3 : ∀ i x, fieldCurl E i x = -dTime (B i) x)
    (h4 : ∀ i x, fieldCurl B i x = εκ * dTime (E i) x) (i : Fin 3) (x : SpaceTime) :
    fieldLaplacian (E i) x - εκ * dTime (dTime (E i)) x = 0 ∧
      fieldLaplacian (B i) x - εκ * dTime (dTime (B i)) x = 0 := by
  have hdivE : fieldDiv E = fun _ => 0 := funext h1
  have hdivB : fieldDiv B = fun _ => 0 := funext h2
  have hcurlE : ∀ j, fieldCurl E j = fun y => (-1 : ℝ) * dTime (B j) y := by
    intro j; funext y; rw [h3 j y]; ring
  have hcurlB : ∀ j, fieldCurl B j = fun y => εκ * dTime (E j) y := by
    intro j; funext y; exact h4 j y
  have hEd : ∀ j, Differentiable ℝ (dTime (E j)) := fun j => pd_differentiable _ (hE j)
  have hBd : ∀ j, Differentiable ℝ (dTime (B j)) := fun j => pd_differentiable _ (hB j)
  have e4 : dSpace i (fun _ : SpaceTime => (0 : ℝ)) x = 0 := by
    simp only [dSpace]; rw [pd_const]
  constructor
  · have e1 := fieldCurl_fieldCurl E hE i x
    rw [hdivE, e4] at e1
    have e2 : fieldCurl (fieldCurl E) i x = (-1 : ℝ) * fieldCurl (fun j => dTime (B j)) i x := by
      rw [fieldCurl_congr _ _ hcurlE]
      exact fieldCurl_const_mul _ _ hBd i x
    have e3 : fieldCurl (fun j => dTime (B j)) i x = εκ * dTime (dTime (E i)) x := by
      rw [fieldCurl_dTime B hB i x, hcurlB i]
      simp only [dTime]
      rw [pd_const_mul _ _ (hEd i)]
    rw [e2, e3] at e1
    linear_combination e1
  · have e1 := fieldCurl_fieldCurl B hB i x
    rw [hdivB, e4] at e1
    have e2 : fieldCurl (fieldCurl B) i x = εκ * fieldCurl (fun j => dTime (E j)) i x := by
      rw [fieldCurl_congr _ _ hcurlB]
      exact fieldCurl_const_mul _ _ hEd i x
    have e3 : fieldCurl (fun j => dTime (E j)) i x = (-1 : ℝ) * dTime (dTime (B i)) x := by
      rw [fieldCurl_dTime E hE i x, hcurlE i]
      simp only [dTime]
      rw [pd_const_mul _ _ (hBd i)]
    rw [e2, e3] at e1
    linear_combination e1

/-- II.06.C02, the wave equations for the fields of the dictionary with the regularity of the
paper: for `a`, `ψ` of class `C²` whose fields `E = -γ X` and `B = γ ∇ × a` are of class `C²`, the
two sourced equations without sources give `∇² E - ε_s κ ∂ₜ² E = 0` and `∇² B - ε_s κ ∂ₜ² B = 0`,
with `ε_s κ = ρ_s / H`. -/
theorem wave_equations_fields_class_two (ρs H γ : ℝ) (hρs : ρs ≠ 0) (hH : H ≠ 0) (hγ : γ ≠ 0)
    (a : Fin 3 → SpaceTime → ℝ) (ψ : SpaceTime → ℝ)
    (ha : ∀ i, ContDiff ℝ 2 (a i)) (hψ : ContDiff ℝ 2 ψ)
    (hE : ∀ i, ContDiff ℝ 2 (electricField γ a ψ i))
    (hB : ∀ i, ContDiff ℝ 2 (magneticField γ a i))
    (h1 : ∀ x, -ρs * fieldDiv (generatorX a ψ) x = 0)
    (h2 : ∀ i x, ρs * dTime (generatorX a ψ i) x + H * fieldCurl (fieldCurl a) i x = 0)
    (i : Fin 3) (x : SpaceTime) :
    (fieldLaplacian (electricField γ a ψ i) x
        - ρs / H * dTime (dTime (electricField γ a ψ i)) x = 0 ∧
      fieldLaplacian (magneticField γ a i) x
        - ρs / H * dTime (dTime (magneticField γ a i)) x = 0) ∧
      ρs / γ ^ 2 * (γ ^ 2 / H) = ρs / H := by
  obtain ⟨m1, m2, m3, m4⟩ := maxwell_form ρs H γ hρs hH hγ a ψ ha hψ (fun _ => 0) (fun _ _ => 0)
    (fun y => by rw [h1 y]; ring) (fun j y => by rw [h2 j y]; ring)
  have hc : ρs / γ ^ 2 * (γ ^ 2 / H) = ρs / H := by field_simp
  refine ⟨wave_equations_of_maxwell_form (ρs / H) (electricField γ a ψ) (magneticField γ a) hE hB
    (fun y => by rw [m1 y]; simp) m2 m3 (fun j y => by rw [m4 j y, hc]; ring) i x, hc⟩

end Fields

section ForceLaw

/-- II.07.T01, premise C1: the coupling term `L_int = q (A_s(r, t) · ṙ - Φ(r, t))` as a function
of the place, the rate of place and the time. -/
noncomputable def couplingLagrangian (q : ℝ) (A : Fin 3 → SpaceTime → ℝ) (Φ : SpaceTime → ℝ)
    (r v : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  q * (∑ j, A j (Fin.cons t r) * v j - Φ (Fin.cons t r))

/-- II.07.T01: the derivative of a function `L(r, ṙ, t)` in the component `i` of the rate. -/
noncomputable def rateDerivative (L : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ) (i : Fin 3)
    (r v : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  deriv (fun u => L r (Function.update v i u) t) (v i)

/-- II.07.T01: the derivative of a function `L(r, ṙ, t)` in the component `i` of the place. -/
noncomputable def placeDerivative (L : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ) (i : Fin 3)
    (r v : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  deriv (fun u => L (Function.update r i u) v t) (r i)

/-- II.07.T01: a sum of fixed coefficients times the components of a vector, as a function of one
component, has that coefficient as its derivative. -/
theorem hasDerivAt_sum_update (c v : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun u => ∑ j, c j * Function.update v i u j) (c i) (v i) := by
  have h : ∀ j, HasDerivAt (fun u => c j * Function.update v i u j)
      (if j = i then c i else 0) (v i) := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, ite_true]
      simpa using (hasDerivAt_id (v j)).const_mul (c j)
    · simp only [Function.update_of_ne hj, hj, ite_false]
      exact hasDerivAt_const _ _
  have hs : HasDerivAt (fun u => ∑ j, c j * Function.update v i u j)
      (∑ j, if j = i then c i else 0) (v i) := HasDerivAt.fun_sum fun j _ => h j
  exact hs.congr_deriv (by simp)

/-- II.07.T01, the derivative of `L_int` in the rate: `∂L_int/∂ṙ_i = q A_{s,i}`. -/
theorem coupling_rate_derivative (q : ℝ) (A : Fin 3 → SpaceTime → ℝ) (Φ : SpaceTime → ℝ)
    (r v : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun u => couplingLagrangian q A Φ r (Function.update v i u) t)
      (q * A i (Fin.cons t r)) (v i) := by
  have h := ((hasDerivAt_sum_update (fun j => A j (Fin.cons t r)) v i).sub_const
    (Φ (Fin.cons t r))).const_mul q
  exact h

/-- II.07.T01: the derivative of a function on time and space along one component of the place is
its partial derivative. -/
theorem hasDerivAt_place_component (f : SpaceTime → ℝ) (r : Fin 3 → ℝ) (t : ℝ) (i : Fin 3)
    (hf : DifferentiableAt ℝ f (Fin.cons t r)) :
    HasDerivAt (fun u => f (Fin.cons t (Function.update r i u)))
      (dSpace i f (Fin.cons t r)) (r i) := by
  have hc : HasDerivAt (fun u => (Fin.cons t (Function.update r i u) : SpaceTime))
      (Pi.single i.succ (1 : ℝ)) (r i) := by
    rw [hasDerivAt_pi]
    intro μ
    refine Fin.cases ?_ (fun j => ?_) μ
    · simpa using hasDerivAt_const (r i) t
    · by_cases hj : j = i
      · subst hj
        simp only [Fin.cons_succ, Function.update_self, Pi.single_eq_same]
        exact hasDerivAt_id (r j)
      · have hne : j.succ ≠ i.succ := fun h => hj (Fin.succ_injective _ h)
        simpa [Function.update_of_ne hj, Pi.single_eq_of_ne hne] using hasDerivAt_const (r i) (r j)
  have hpt : (Fin.cons t (Function.update r i (r i)) : SpaceTime) = Fin.cons t r := by
    rw [Function.update_eq_self]
  have hf' : DifferentiableAt ℝ f (Fin.cons t (Function.update r i (r i))) := by rw [hpt]; exact hf
  have h := hf'.hasFDerivAt.comp_hasDerivAt (r i) hc
  rw [hpt] at h
  exact h

/-- II.07.T01, the derivative of `L_int` in the place: `∂L_int/∂r_i = q (ṙ_j ∂_i A_{s,j} - ∂_i
Φ)`, for fields differentiable at the place of the particle. -/
theorem coupling_place_derivative (q : ℝ) (A : Fin 3 → SpaceTime → ℝ) (Φ : SpaceTime → ℝ)
    (r v : Fin 3 → ℝ) (t : ℝ) (i : Fin 3)
    (hA : ∀ j, DifferentiableAt ℝ (A j) (Fin.cons t r))
    (hΦ : DifferentiableAt ℝ Φ (Fin.cons t r)) :
    HasDerivAt (fun u => couplingLagrangian q A Φ (Function.update r i u) v t)
      (q * (∑ j, v j * dSpace i (A j) (Fin.cons t r) - dSpace i Φ (Fin.cons t r))) (r i) := by
  have hs : HasDerivAt (fun u => ∑ j, A j (Fin.cons t (Function.update r i u)) * v j)
      (∑ j, dSpace i (A j) (Fin.cons t r) * v j) (r i) :=
    HasDerivAt.fun_sum fun j _ => (hasDerivAt_place_component (A j) r t i (hA j)).mul_const (v j)
  have h := (hs.sub (hasDerivAt_place_component Φ r t i hΦ)).const_mul q
  refine h.congr_deriv ?_
  congr 2
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- II.07.T01, as worded, with the addition of `L_m`: for `L = L_m + L_int`, with `L_m`
differentiable in the component `i` of the rate along the history and of the place at the time
`t`, and fields differentiable at the place of the particle, the Euler–Lagrange equation `d/dt
∂L/∂ṙ_i = ∂L/∂r_i` holds at `t` exactly when `d/dt ∂L_m/∂ṙ_i - ∂L_m/∂r_i = q (E + ṙ × B)_i`, with
`E = -∇Φ - ∂ₜA_s` and `B = ∇ × A_s`. The derivatives of `L_int` are computed, not assumed. -/
theorem euler_lagrange_iff_force_law (q : ℝ) (A : Fin 3 → SpaceTime → ℝ) (Φ : SpaceTime → ℝ)
    (Lm : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ → ℝ) (r v : ℝ → Fin 3 → ℝ) (t : ℝ) (i : Fin 3)
    (hA : ∀ j, DifferentiableAt ℝ (A j) (historyPoint r t))
    (hΦ : DifferentiableAt ℝ Φ (historyPoint r t))
    (hr : HasDerivAt r (v t) t)
    (hLv : ∀ s, DifferentiableAt ℝ (fun u => Lm (r s) (Function.update (v s) i u) s) (v s i))
    (hLr : DifferentiableAt ℝ (fun u => Lm (Function.update (r t) i u) (v t) t) (r t i)) :
    HasDerivAt
        (fun s => rateDerivative (fun r v t => Lm r v t + couplingLagrangian q A Φ r v t) i
          (r s) (v s) s)
        (placeDerivative (fun r v t => Lm r v t + couplingLagrangian q A Φ r v t) i
          (r t) (v t) t) t ↔
      HasDerivAt (fun s => rateDerivative Lm i (r s) (v s) s)
        (placeDerivative Lm i (r t) (v t) t
          + q * ((-dSpace i Φ (historyPoint r t) - dTime (A i) (historyPoint r t))
            + (v t ⨯₃ fun k => fieldCurl A k (historyPoint r t)) i)) t := by
  have e1 : (fun s => rateDerivative (fun r v t => Lm r v t + couplingLagrangian q A Φ r v t) i
      (r s) (v s) s)
      = fun s => rateDerivative Lm i (r s) (v s) s + q * A i (historyPoint r s) := by
    funext s
    exact ((hLv s).hasDerivAt.add (coupling_rate_derivative q A Φ (r s) (v s) s i)).deriv
  have e2 : placeDerivative (fun r v t => Lm r v t + couplingLagrangian q A Φ r v t) i
      (r t) (v t) t
      = placeDerivative Lm i (r t) (v t) t
        + q * (∑ j, v t j * dSpace i (A j) (historyPoint r t) - dSpace i Φ (historyPoint r t)) :=
    (hLr.hasDerivAt.add (coupling_place_derivative q A Φ (r t) (v t) t i hA hΦ)).deriv
  obtain ⟨hrate, halg⟩ := force_law_along_history q A Φ r (v t) t hA hr i
  rw [e1, e2]
  constructor
  · intro h
    have h' := h.sub hrate
    have ef : ((fun s => rateDerivative Lm i (r s) (v s) s + q * A i (historyPoint r s))
        - fun s => q * A i (historyPoint r s)) = fun s => rateDerivative Lm i (r s) (v s) s := by
      funext s; simp
    rw [ef] at h'
    refine h'.congr_deriv ?_
    rw [← halg]; ring
  · intro h
    have h' : HasDerivAt
        (fun s => rateDerivative Lm i (r s) (v s) s + q * A i (historyPoint r s)) _ t :=
      h.add hrate
    refine h'.congr_deriv ?_
    rw [← halg]; ring

/-- II.07.T01, for `L_m = m |ṙ|² / 2`: the derivative of `L_m` in the rate is `m ṙ_i` and its
derivative in the place is zero. -/
theorem kinetic_lagrangian_partial_derivatives (m : ℝ) (r v : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    HasDerivAt (fun u => (fun (_ : Fin 3 → ℝ) (w : Fin 3 → ℝ) (_ : ℝ) => m / 2 * ∑ j, w j ^ 2)
        r (Function.update v i u) t) (m * v i) (v i) ∧
      HasDerivAt (fun u => (fun (_ : Fin 3 → ℝ) (w : Fin 3 → ℝ) (_ : ℝ) => m / 2 * ∑ j, w j ^ 2)
        (Function.update r i u) v t) 0 (r i) := by
  constructor
  · have h : ∀ j, HasDerivAt (fun u => Function.update v i u j ^ 2)
        (if j = i then 2 * v i else 0) (v i) := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, ite_true]
        simpa using hasDerivAt_pow 2 (v j)
      · simp only [Function.update_of_ne hj, hj, ite_false]
        exact hasDerivAt_const _ _
    have hs : HasDerivAt (fun u => ∑ j, Function.update v i u j ^ 2)
        (∑ j, if j = i then 2 * v i else 0) (v i) := HasDerivAt.fun_sum fun j _ => h j
    exact (hs.const_mul (m / 2)).congr_deriv (by simp; ring)
  · exact hasDerivAt_const _ _

/-- II.07.T01, for `L_m = m |ṙ|² / 2`, as worded: the Euler–Lagrange equation of `L_m + L_int`
holds at `t` exactly when `m r̈_i = q (E + ṙ × B)_i`, the left side being the rate of `m ṙ_i`. -/
theorem euler_lagrange_kinetic_iff_force_law (m q : ℝ) (A : Fin 3 → SpaceTime → ℝ)
    (Φ : SpaceTime → ℝ) (r v : ℝ → Fin 3 → ℝ) (t : ℝ) (i : Fin 3)
    (hA : ∀ j, DifferentiableAt ℝ (A j) (historyPoint r t))
    (hΦ : DifferentiableAt ℝ Φ (historyPoint r t))
    (hr : HasDerivAt r (v t) t) :
    HasDerivAt
        (fun s => rateDerivative
          (fun r v t => m / 2 * ∑ j, v j ^ 2 + couplingLagrangian q A Φ r v t) i (r s) (v s) s)
        (placeDerivative
          (fun r v t => m / 2 * ∑ j, v j ^ 2 + couplingLagrangian q A Φ r v t) i (r t) (v t) t)
        t ↔
      HasDerivAt (fun s => m * v s i)
        (q * ((-dSpace i Φ (historyPoint r t) - dTime (A i) (historyPoint r t))
          + (v t ⨯₃ fun k => fieldCurl A k (historyPoint r t)) i)) t := by
  have hk := fun s => kinetic_lagrangian_partial_derivatives m (r s) (v s) s i
  have h := euler_lagrange_iff_force_law q A Φ (fun _ w _ => m / 2 * ∑ j, w j ^ 2) r v t i hA hΦ hr
    (fun s => (hk s).1.differentiableAt) (hk t).2.differentiableAt
  have e1 : (fun s => rateDerivative (fun (_ : Fin 3 → ℝ) (w : Fin 3 → ℝ) (_ : ℝ) =>
      m / 2 * ∑ j, w j ^ 2) i (r s) (v s) s) = fun s => m * v s i :=
    funext fun s => (hk s).1.deriv
  have e2 : placeDerivative (fun (_ : Fin 3 → ℝ) (w : Fin 3 → ℝ) (_ : ℝ) =>
      m / 2 * ∑ j, w j ^ 2) i (r t) (v t) t = 0 := (hk t).2.deriv
  rw [e1, e2, zero_add] at h
  exact h

end ForceLaw

section Statistics

open AbstractPhysics.AbstractStructure.Statistics
open AbstractPhysics.ClassicalPhysics.StatisticalMechanics
open AbstractPhysics.ClassicalPhysics.Thermodynamics

/-- II.08.X01, that every list of weights is a state: for weights `p_i ≥ 0` with `Σ p_i = 1` on
finitely many levels, the mean `X ↦ Σ p_i X_i` on the functions of the level is a state in the
sense used by II.08.T03 (linear, one on the unit, real and not negative on `X* X`). The statements
on the covariance of an aggregate therefore hold for every list of weights. -/
theorem weights_are_state {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) :
    ∃ s : State (ι → ℂ), ∀ X : ι → ℂ, s.φ X = ∑ i, (p i : ℂ) * X i := by
  let φ : (ι → ℂ) →ₗ[ℂ] ℂ := ∑ i, (p i : ℂ) • (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ)
  have hφ : ∀ X : ι → ℂ, φ X = ∑ i, (p i : ℂ) * X i := by
    intro X
    simp [φ, LinearMap.sum_apply]
  have hsq : ∀ X : ι → ℂ, φ (star X * X)
      = ((∑ i, p i * Complex.normSq (X i) : ℝ) : ℂ) := by
    intro X
    rw [hφ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    simp
  refine ⟨⟨φ, ?_, ?_, ?_⟩, hφ⟩
  · rw [hφ]
    have : (∑ i, (p i : ℂ) * (1 : ι → ℂ) i) = ((∑ i, p i : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; simp
    rw [this, h1]; simp
  · intro X
    rw [hsq, Complex.ofReal_re]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (Complex.normSq_nonneg _)
  · intro X
    rw [hsq, Complex.ofReal_im]

/-- II.08.C02, the passage from the balance as displayed to its logarithmic form: for positive
rates, `W_ij e^{-β E_j} = W_ji e^{-β E_i}` gives `ln W_ij - ln W_ji = β (E_j - E_i)`. -/
theorem detailed_balance_log_form (Wij Wji Ei Ej β : ℝ) (hij : 0 < Wij) (hji : 0 < Wji)
    (h : Wij * Real.exp (-β * Ej) = Wji * Real.exp (-β * Ei)) :
    Real.log Wij - Real.log Wji = β * (Ej - Ei) := by
  have h' := congrArg Real.log h
  rw [Real.log_mul hij.ne' (Real.exp_pos _).ne', Real.log_mul hji.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp] at h'
  linarith

/-- II.08.C02 (3), the two-level solution for a process that starts at the time zero: a weight
that is continuous for `t ≥ 0` and satisfies `ṗ = a (1 - p) - b p` there (as a derivative from the
right) is `π + (p₀ - π) e^{-(a+b)t}` with `π = a / (a + b)`. -/
theorem two_level_solution_unique_from_start (a b : ℝ) (hab : a + b ≠ 0) (p : ℝ → ℝ)
    (hc : ContinuousOn p (Set.Ici 0))
    (hp : ∀ t, 0 ≤ t → HasDerivWithinAt p (a * (1 - p t) - b * p t) (Set.Ici t) t)
    (t : ℝ) (ht : 0 ≤ t) :
    p t = a / (a + b) + (p 0 - a / (a + b)) * Real.exp (-((a + b) * t)) := by
  have hg : ∀ x ∈ Set.Ico 0 t,
      HasDerivWithinAt (fun u => (p u - a / (a + b)) * Real.exp ((a + b) * u)) 0 (Set.Ici x) x := by
    intro x hx
    have h1 : HasDerivAt (fun u : ℝ => Real.exp ((a + b) * u))
        (Real.exp ((a + b) * x) * (a + b)) x := by
      have h := ((hasDerivAt_id x).const_mul (a + b)).exp
      simpa using h
    have h := ((hp x hx.1).sub_const (a / (a + b))).mul h1.hasDerivWithinAt
    convert h using 1
    field_simp
    ring
  have hcont : ContinuousOn (fun u => (p u - a / (a + b)) * Real.exp ((a + b) * u))
      (Set.Icc 0 t) := by
    have hc' : ContinuousOn p (Set.Icc 0 t) := hc.mono Set.Icc_subset_Ici_self
    exact (hc'.sub continuousOn_const).mul (by fun_prop)
  have hconst := constant_of_has_deriv_right_zero hcont hg t ⟨ht, le_rfl⟩
  simp only [mul_zero, Real.exp_zero, mul_one] at hconst
  have he : Real.exp ((a + b) * t) * Real.exp (-((a + b) * t)) = 1 := by
    rw [← Real.exp_add]; simp
  have : p t - a / (a + b) = (p 0 - a / (a + b)) * Real.exp (-((a + b) * t)) := by
    rw [← hconst, mul_assoc, he, mul_one]
  linarith

variable {ι : Type*}

/-- II.09.T02, the total differential `dF = -S dT + δW_on` along a path on which the temperature
and the levels change together: for levels `E_i(y)` depending on a parameter and `F = -T ln Z`,
along a differentiable path `(T(u), y(u))` the rate of `F` is `-S Ṫ + ⟨∂E/∂y⟩ ẏ`, with `S = β U +
ln Z` and the mean taken in the Gibbs weights. -/
theorem free_energy_total_differential (s : Finset ι) (hs : s.Nonempty) (E E' : ι → ℝ → ℝ)
    (T y : ℝ → ℝ) (T' y' u₀ : ℝ) (hT0 : T u₀ ≠ 0)
    (hE : ∀ i ∈ s, HasDerivAt (E i) (E' i (y u₀)) (y u₀))
    (hT : HasDerivAt T T' u₀) (hy : HasDerivAt y y' u₀) :
    HasDerivAt (fun u => -T u * Real.log (levelMoment s (fun i => E i (y u)) 0 (1 / T u)))
      (-((1 / T u₀) * (levelMoment s (fun i => E i (y u₀)) 1 (1 / T u₀)
              / levelMoment s (fun i => E i (y u₀)) 0 (1 / T u₀))
            + Real.log (levelMoment s (fun i => E i (y u₀)) 0 (1 / T u₀))) * T'
        + (∑ i ∈ s, Real.exp (-(1 / T u₀) * E i (y u₀))
              / levelMoment s (fun i => E i (y u₀)) 0 (1 / T u₀) * E' i (y u₀)) * y') u₀ := by
  have hZ : 0 < levelMoment s (fun i => E i (y u₀)) 0 (1 / T u₀) :=
    (finite_levels_assembled s hs _ _).1
  have hinv : HasDerivAt (fun u => 1 / T u) (-T' / T u₀ ^ 2) u₀ := by
    have h := (hasDerivAt_const u₀ (1 : ℝ)).div hT hT0
    refine h.congr_deriv ?_
    ring
  have hterm : ∀ i ∈ s, HasDerivAt (fun u => Real.exp (-(1 / T u) * E i (y u)))
      (Real.exp (-(1 / T u₀) * E i (y u₀))
        * (-(-T' / T u₀ ^ 2) * E i (y u₀) + -(1 / T u₀) * (E' i (y u₀) * y'))) u₀ := by
    intro i hi
    exact ((hinv.neg).mul ((hE i hi).comp u₀ hy)).exp
  have hsum : HasDerivAt (fun u => levelMoment s (fun i => E i (y u)) 0 (1 / T u))
      (∑ i ∈ s, Real.exp (-(1 / T u₀) * E i (y u₀))
        * (-(-T' / T u₀ ^ 2) * E i (y u₀) + -(1 / T u₀) * (E' i (y u₀) * y'))) u₀ := by
    have h := HasDerivAt.fun_sum (u := s) fun i hi => hterm i hi
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    simp [levelMoment]
  have h := (hT.neg).mul (hsum.log hZ.ne')
  refine h.congr_deriv ?_
  have e1 : (∑ i ∈ s, Real.exp (-(1 / T u₀) * E i (y u₀))
        * (-(-T' / T u₀ ^ 2) * E i (y u₀) + -(1 / T u₀) * (E' i (y u₀) * y')))
      = (T' / T u₀ ^ 2) * levelMoment s (fun i => E i (y u₀)) 1 (1 / T u₀)
        - (y' / T u₀) * ∑ i ∈ s, Real.exp (-(1 / T u₀) * E i (y u₀)) * E' i (y u₀) := by
    unfold levelMoment
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have e2 : (∑ i ∈ s, Real.exp (-(1 / T u₀) * E i (y u₀))
        / levelMoment s (fun i => E i (y u₀)) 0 (1 / T u₀) * E' i (y u₀))
      = (∑ i ∈ s, Real.exp (-(1 / T u₀) * E i (y u₀)) * E' i (y u₀))
        / levelMoment s (fun i => E i (y u₀)) 0 (1 / T u₀) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e1, e2]
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- II.10.T03, that the weight itself tends to zero: as `β → ∞` the Gibbs weight of every level
that lies above some level of the system tends to zero. -/
theorem excited_weight_tendsto_zero (s : Finset ι) (E : ι → ℝ) (i₀ : ι) (h₀ : i₀ ∈ s) (i : ι)
    (hi : E i₀ < E i) :
    Tendsto (fun β : ℝ => Real.exp (-β * E i) / levelMoment s E 0 β) atTop (𝓝 0) := by
  refine squeeze_zero (fun β => ?_) (fun β => excited_weight_le s E i₀ h₀ i β)
    (excited_weight_vanishes (E i - E i₀) (sub_pos.mpr hi))
  have hZ : 0 < levelMoment s E 0 β := (finite_levels_assembled s ⟨i₀, h₀⟩ E β).1
  positivity

end Statistics

section Steps

open AbstractPhysics.ClassicalPhysics.Thermodynamics

/-- II.10.C08, the sequence of steps with fresh reservoirs that may have different sets of
levels: if the weights of the system are positive at the start and before each step the reservoir
of that step has positive weights and is uncorrelated with the system, the weights of the system
are positive after every step; no level is emptied. -/
theorem system_weights_stay_positive_any_reservoirs {σ : Type*} [Fintype σ] (ρ : ℕ → Type*)
    [∀ k, Fintype (ρ k)] [∀ k, Nonempty (ρ k)]
    (A : ∀ k, σ × ρ k → σ × ρ k → ℝ) (r : ∀ k, ρ k → ℝ) (p : ℕ → σ → ℝ)
    (hA : ∀ k i j, 0 ≤ A k i j) (hrow : ∀ k i, ∑ j, A k i j = 1)
    (hr : ∀ k x, 0 < r k x) (h0 : ∀ s, 0 < p 0 s)
    (hstep : ∀ k s, p (k + 1) s = ∑ x : ρ k, ∑ j : σ × ρ k, A k (s, x) j * (p k j.1 * r k j.2)) :
    ∀ k s, 0 < p k s := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih =>
    intro s
    obtain ⟨m, hm, hmle⟩ := exists_pos_lower_bound
      (fun j : σ × ρ k => p k j.1 * r k j.2) (fun j => mul_pos (ih j.1) (hr k j.2))
    have h := lowest_level_not_reached (A k) (fun j => p k j.1 * r k j.2) m hm (hA k) (hrow k)
      hmle {s} (Finset.singleton_nonempty s)
    rw [Finset.sum_singleton] at h
    rw [hstep]
    exact h

/-- II.10.C08, as worded: for a system with a level beside the lowest, whose weights are all
positive, and finite reservoirs in Gibbs weights at any temperatures, with sets of levels that may
differ from step to step, after any finite sequence of steps each with a fresh reservoir the
system is not exactly in its lowest level `s₀`: its weights are not those of that level alone. -/
theorem lowest_level_not_reached_by_steps {σ : Type*} [Fintype σ] [DecidableEq σ] (ρ : ℕ → Type*)
    [∀ k, Fintype (ρ k)] [∀ k, Nonempty (ρ k)]
    (A : ∀ k, σ × ρ k → σ × ρ k → ℝ) (Er : ∀ k, ρ k → ℝ) (β : ℕ → ℝ) (p : ℕ → σ → ℝ)
    (hA : ∀ k i j, 0 ≤ A k i j) (hrow : ∀ k i, ∑ j, A k i j = 1) (h0 : ∀ s, 0 < p 0 s)
    (hstep : ∀ k s, p (k + 1) s = ∑ x : ρ k, ∑ j : σ × ρ k,
      A k (s, x) j * (p k j.1 * (Real.exp (-β k * Er k j.2) / ∑ z, Real.exp (-β k * Er k z))))
    (s₀ : σ) (hlevel : ∃ s₁, s₁ ≠ s₀) (k : ℕ) : p k ≠ Pi.single s₀ 1 := by
  have hpos := system_weights_stay_positive_any_reservoirs ρ A
    (fun k x => Real.exp (-β k * Er k x) / ∑ z, Real.exp (-β k * Er k z)) p hA hrow
    (fun k x => div_pos (Real.exp_pos _)
      (Finset.sum_pos (fun z _ => Real.exp_pos _) Finset.univ_nonempty)) h0 hstep
  obtain ⟨s₁, hs₁⟩ := hlevel
  intro h
  have h1 := hpos k s₁
  rw [h, Pi.single_eq_of_ne hs₁] at h1
  exact lt_irrefl _ h1

end Steps

end PhaseOne.CoverageClassicalFurther
