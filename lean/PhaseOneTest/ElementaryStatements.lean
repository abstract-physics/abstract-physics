import AbstractPhysics.Unification.FurtherStatements.ElementaryStatements

/-!
# Tests of the elementary statements

The statements of `ElementaryStatements` that have parameters or hypotheses are used here on
concrete instances, so that a change of a statement that made it empty or unusable would fail
to compile. Not used here: the closed statements, which have no parameter to instantiate
(`no_induced_evolution`, `ratio_depends_on_state`, `no_global_factor`, `zero_set_grows`,
`composition_example`, `three_slices`, `modulo_seven_example`, `legendre_map_not_injective`,
`dense_reading_step`, `sqrt_two_response`, `two_constants_one_direction`,
`two_constants_two_directions`, `mixed_level_weight`, `scale_average_numbers`,
`criterion_cases`), and `uniform_entropy`, whose only
parameter is the finite type, and `number_state_mean_amplitude_zero`, which is the composition
of `lowering_shifts_number` and `number_state_mean_zero`, both used here; its hypothesis, the
commutation relation on an inner product space, has no instance in finite dimension other
than the zero space.
-/

open scoped TensorProduct

namespace PhaseOneTest

open AbstractPhysics.Unification.FurtherStatements

theorem test_history (t : ℝ) : HasDerivAt (fun s : ℝ => (3 : ℝ) * s) 3 t := by
  simpa using (hasDerivAt_id t).const_mul (3 : ℝ)

/-- The rate of the kinetic energy on the line, for the history `v(s) = 3 s` and mass `2`. -/
theorem test_kinetic_energy_rate (t : ℝ) :
    HasDerivAt (fun s : ℝ => (2 : ℝ) / 2 * ‖(3 : ℝ) * s‖ ^ 2)
      (inner ℝ ((2 : ℝ) • (3 : ℝ)) (3 * t)) t :=
  kinetic_energy_rate 2 (fun s : ℝ => (3 : ℝ) * s) 3 t (test_history t)

/-- The same history with a force `6 + 3 t` and a damping of coefficient one. -/
theorem test_damped_energy_rate (t : ℝ) :
    HasDerivAt (fun s : ℝ => (2 : ℝ) / 2 * ‖(3 : ℝ) * s‖ ^ 2)
      (inner ℝ (6 + 3 * t) (3 * t) - 1 * ‖(3 : ℝ) * t‖ ^ 2) t :=
  damped_energy_rate 2 1 (fun s : ℝ => (3 : ℝ) * s) 3 (6 + 3 * t) t (test_history t)
    (by simp; ring)

theorem test_damping_term : -((2 : ℝ) * ‖(3 : ℝ)‖ ^ 2) ≤ 0 :=
  damping_term_nonpos 2 (by norm_num) (3 : ℝ)

/-- A Lagrangian of degree one on the line at the rate `2`. -/
theorem test_degree_one :
    inner ℝ (((5 : ℝ) / ‖(2 : ℝ)‖) • (2 : ℝ)) (2 : ℝ) - 5 * ‖(2 : ℝ)‖ = 0 :=
  degree_one_energy_zero 5 (2 : ℝ) (by norm_num)

theorem test_degree_one_direction :
    ((5 : ℝ) / ‖(3 : ℝ) • (2 : ℝ)‖) • ((3 : ℝ) • (2 : ℝ)) = ((5 : ℝ) / ‖(2 : ℝ)‖) • (2 : ℝ) :=
  degree_one_momentum_direction 5 3 (by norm_num) (2 : ℝ) (by norm_num)

theorem test_vanishing_momentum : HasDerivAt (fun _ : ℝ => (3 : ℝ) ^ 2 / 2 - 5) 0 7 :=
  vanishing_momentum 3 5 7

/-- The label of a product, for the maps that multiply by two and by three. -/
theorem test_label_of_product (u v : ℚ) :
    (((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).rTensor ℚ
        + ((3 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)).lTensor ℚ) (u ⊗ₜ[ℚ] v)
      = ((2 : ℚ) + 3) • (u ⊗ₜ[ℚ] v) :=
  label_of_product _ _ u v 2 3 (by simp) (by simp)

/-- Readings that separate: the two coordinates of a pair of integers, and a shift carried by
a shift. -/
theorem test_intertwines (x : ℤ × ℤ) :
    (fun p : ℤ × ℤ => (p.1 + 1, p.2)) (x.1 + 2, x.2) = ((x.1 + 1) + 2, x.2) :=
  intertwines_of_separating (ι := Bool) (Z := fun _ => ℤ)
    (fun p : ℤ × ℤ => (p.1 + 1, p.2)) (fun p => (p.1 + 2, p.2)) (fun p => (p.1 + 2, p.2))
    (fun b p => if b then p.1 else p.2)
    (fun y y' h => Prod.ext (by simpa using h true) (by simpa using h false))
    (fun b p => by cases b <;> simp <;> ring) x

/-- The compression of a matrix by a projection that commutes with it, to the third power. -/
theorem test_compression_powers :
    ((!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![2, 0; 0, 3] * !![1, 0; 0, 0]) ^ 3
        * !![1, 0; 0, 0] = !![2, 0; 0, 3] ^ 3 * !![1, 0; 0, 0] :=
  compression_powers _ _ (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]) 3

/-- The identity of second order for a projection and a matrix that does not commute with it. -/
theorem test_compression_second_order :
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![2, 1; 1, 3] * !![2, 1; 1, 3] * !![1, 0; 0, 0]
        - (!![1, 0; 0, 0] * !![2, 1; 1, 3] * !![1, 0; 0, 0])
          * (!![1, 0; 0, 0] * !![2, 1; 1, 3] * !![1, 0; 0, 0])
      = !![1, 0; 0, 0] * !![2, 1; 1, 3] * (1 - !![1, 0; 0, 0]) * !![2, 1; 1, 3] * !![1, 0; 0, 0] :=
  compression_second_order _ _
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply])

/-- Three joint levels with energies `7, 7, 1`: the step exchanges the first two. -/
def testEnergy : Fin 3 → ℝ := ![7, 7, 1]

def testStep : Fin 3 → Fin 3 → ℝ := fun i j => (!![0, 1, 0; 1, 0, 0; 0, 0, 1] : Matrix _ _ ℝ) i j

theorem test_joint_step (p : Fin 3 → ℝ) :
    ∑ i, testEnergy i * ∑ j, testStep i j * p j = ∑ j, testEnergy j * p j :=
  joint_step_keeps_mean_energy testStep testEnergy p
    (fun j => by fin_cases j <;> simp [testStep, Fin.sum_univ_three])
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [testStep, testEnergy])

theorem test_joint_step_balance : (5 : ℝ) - 3 = -(1 - 3) :=
  joint_step_balance 3 5 3 1 (by norm_num)

/-- The separation of a decaying pair at one set of numbers. -/
theorem test_decaying_pair :
    (1 : ℝ) * 1 * (Real.exp (-(2 * 1)) - Real.exp (-(1 * 1))) / (1 - 2) ≠ 0 :=
  decaying_pair_separates 1 1 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem test_scale_from_two_readings : (3 : ℝ) = (7 + 2 * 1) / 3 :=
  scale_from_two_readings 2 3 1 3 7 (by norm_num) (by norm_num)

/-- The frequency ratio for clock rates `2` and `4`. -/
theorem test_frequency_ratio : (6 : ℝ) / 3 = 4 / 2 :=
  frequency_ratio 2 4 6 3 12 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

theorem test_euclidean_null (x y : ℝ) (h : x ^ 2 + y ^ 2 = 0) : x = 0 :=
  (euclidean_null_is_zero x y h).1

theorem test_not_cancellable :
    (!![1, 0; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) ≠ !![1, 0; 0, 2] :=
  (not_cancellable 4).2.2

/-- The identity matrix is not annihilated by the pairing. -/
theorem test_trace_pairing :
    ¬ ∀ ρ : Matrix (Fin 2) (Fin 2) ℂ, (ρ * (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 0 :=
  fun h => one_ne_zero ((trace_pairing_separates (1 : Matrix (Fin 2) (Fin 2) ℂ)).mp h)

theorem test_pure_states (C : ℂ →ₗ[ℂ] ℂ) (h : ∀ x : ℂ, inner ℂ (C x) x = 0) : C 1 = 0 := by
  rw [(pure_states_separate C).mp h]; rfl

/-- The reduced states for the component `√(1/2)`. -/
theorem test_reduced_state (i j : Fin 2) :
    ∑ k : Fin 2, (if i = k then Real.sqrt (1 / 2) else 0) * (if j = k then Real.sqrt (1 / 2) else 0)
      = if i = j then 1 / 2 else 0 :=
  reduced_state_of_diagonal_pair _ (Real.mul_self_sqrt (by norm_num)) i j

theorem test_reduced_state_second (i j : Fin 2) :
    ∑ k : Fin 2, (if k = i then Real.sqrt (1 / 2) else 0) * (if k = j then Real.sqrt (1 / 2) else 0)
      = if i = j then 1 / 2 else 0 :=
  reduced_state_of_diagonal_pair_second _ (Real.mul_self_sqrt (by norm_num)) i j

theorem test_newtonian_remainder :
    1 + (3 : ℝ) / 2 - Real.sqrt (1 + 3) ≤ 3 ^ 2 / 8 :=
  (newtonian_energy_remainder 3 (by norm_num)).2

/-- The Lagrangian of chapter 2 on the line, with `V(x) = 5 x`. -/
theorem test_newtonian_lagrangian (q v : ℝ) :
    HasFDerivAt (fun x : ℝ => (2 : ℝ) / 2 * ‖v‖ ^ 2 - (5 : ℝ) * x)
      (-((5 : ℝ) • ContinuousLinearMap.id ℝ ℝ)) q :=
  (newtonian_lagrangian_derivatives 2 (fun x : ℝ => (5 : ℝ) * x)
    ((5 : ℝ) • ContinuousLinearMap.id ℝ ℝ) q v
    (by simpa using (hasFDerivAt_id q).const_mul (5 : ℝ))).2

/-- The equation of motion for the history `v(s) = 3 s` and mass `2`: the force is `6`. -/
theorem test_newtonian_equation (t : ℝ) (g : ℝ)
    (h : HasDerivAt (fun s : ℝ => (2 : ℝ) • ((3 : ℝ) * s)) (-g) t) : (2 : ℝ) • (3 : ℝ) = -g :=
  newtonian_equation 2 (fun s : ℝ => (3 : ℝ) * s) 3 g t (test_history t) h

/-- The identity matrix is unitary: its weights have row sums one. -/
theorem test_unitary_weights (i : Fin 3) :
    ∑ j, Complex.normSq ((1 : Matrix (Fin 3) (Fin 3) ℂ) i j) = 1 :=
  (unitary_weights_doubly_stochastic 1 (Submonoid.one_mem _)).1 i

/-- With the identity matrix, no change of basis: the two entropies are compared as stated. -/
theorem test_sudden_change (p : Fin 2 → ℝ) (hp : ∀ a, 0 ≤ p a) :
    AbstractPhysics.AbstractStructure.Statistics.shannon p ≤
      AbstractPhysics.AbstractStructure.Statistics.shannon
        (fun b => ∑ a, Complex.normSq ((1 : Matrix (Fin 2) (Fin 2) ℂ) b a) * p a) :=
  sudden_change_entropy 1 (Submonoid.one_mem _) p hp

/-- For `m = 2` the vector `(1, 1, 0)` is a solution and `(0, 0, 1)` is not. -/
theorem test_no_dimension_selected :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec ![1, 1, 0] =
      (Matrix.diagonal (fun i : Fin 3 => if i = Fin.last 2 then (2 : ℝ) else 1)).mulVec ![1, 1, 0])
    ∧ ¬ ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec ![0, 0, 1] =
      (Matrix.diagonal (fun i : Fin 3 => if i = Fin.last 2 then (2 : ℝ) else 1)).mulVec ![0, 0, 1]) :=
  ⟨(no_dimension_selected 2 ![1, 1, 0]).mpr rfl,
    fun h => one_ne_zero ((no_dimension_selected 2 ![0, 0, 1]).mp h)⟩

theorem test_no_dimension_selected_dim :
    Module.finrank ℝ (LinearMap.ker
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 => ℝ) (Fin.last 5))) = 5 :=
  no_dimension_selected_dim 5

/-- The weights `(1/3, 2/3)` have an entropy at most `ln 2`. -/
theorem test_uniform_maximum :
    -∑ i : Fin 2, (![1 / 3, 2 / 3] : Fin 2 → ℝ) i * Real.log ((![1 / 3, 2 / 3] : Fin 2 → ℝ) i)
      ≤ Real.log (Fintype.card (Fin 2)) :=
  uniform_maximizes_entropy _ (by intro i; fin_cases i <;> norm_num)
    (by rw [Fin.sum_univ_two]; norm_num)

/-- The quantity after one exchange for the weight `1/2`, and for the pure state with weights
`(1/4, 3/4)` against Gibbs weights `(1/3, 2/3)`. -/
theorem test_exchange_quantity : 0 < -Real.log (1 / 2) :=
  exchange_quantity_positive (1 / 2) (by norm_num) (by norm_num)

theorem test_exchange_quantity_mean :
    0 < ∑ i : Fin 2, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i *
      (-Real.log ((![1 / 3, 2 / 3] : Fin 2 → ℝ) i)) :=
  exchange_quantity_positive_mean _ _ (by intro i; fin_cases i <;> norm_num)
    (by rw [Fin.sum_univ_two]; norm_num) (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)

theorem test_exchange_returns : Prod.swap (Prod.swap ((1 : ℕ), (2 : ℕ))) = (1, 2) :=
  exchange_returns _

theorem test_newtonian_identity :
    (1 + (1 : ℝ) / 10) * (2 * 3) - 2 * (1 + 8 / 2 + 1 / 10)
      = 2 * ((3 - 1 - 8 / 2) * (1 + 1 / 10) + 1 / 10 * 8 / 2) :=
  newtonian_energy_identity 2 (1 / 10) 8 3

/-- The hypothesis of `lowering_commutator` is not empty: on real polynomials the derivative
and the multiplication by `X` satisfy `a a† - a† a = 1`. -/
theorem test_polynomial_pair :
    (Polynomial.derivative : Module.End ℝ (Polynomial ℝ)) * LinearMap.mulLeft ℝ Polynomial.X
      - LinearMap.mulLeft ℝ Polynomial.X * Polynomial.derivative = 1 := by
  apply LinearMap.ext
  intro p
  simp [Polynomial.derivative_mul]

theorem test_lowering_commutator :
    (Polynomial.derivative : Module.End ℝ (Polynomial ℝ)) *
        ((2 : ℝ) • (LinearMap.mulLeft ℝ Polynomial.X * Polynomial.derivative)
          - (3 : ℝ) • (Polynomial.derivative + LinearMap.mulLeft ℝ Polynomial.X))
      - ((2 : ℝ) • (LinearMap.mulLeft ℝ Polynomial.X * Polynomial.derivative)
          - (3 : ℝ) • (Polynomial.derivative + LinearMap.mulLeft ℝ Polynomial.X))
        * Polynomial.derivative
      = (2 : ℝ) • (Polynomial.derivative : Module.End ℝ (Polynomial ℝ))
        - (3 : ℝ) • (1 : Module.End ℝ (Polynomial ℝ)) :=
  lowering_commutator _ _ 2 3 test_polynomial_pair

/-- Multiplication on the line is bilinear and not zero, so it is not odd under the change of
sign of both arguments. -/
theorem test_odd_bilinear :
    ¬ ∀ x y : ℝ, LinearMap.mul ℝ ℝ (-x) (-y) = -(LinearMap.mul ℝ ℝ x y) := fun h => by
  have h0 := odd_bilinear_is_zero (LinearMap.mul ℝ ℝ) h
  have h1 : LinearMap.mul ℝ ℝ 1 1 = 0 := by rw [h0]; rfl
  simp at h1

/-- On `ℂ`, with the number operator `0` and `n = 0`: a vector with `N φ = -φ` is orthogonal
to `1`, so it is zero. -/
theorem test_number_state (φ : ℂ) (h : (0 : ℂ →ₗ[ℂ] ℂ) φ = ((0 : ℝ) - 1 : ℂ) • φ) :
    inner ℂ (1 : ℂ) φ = 0 :=
  number_state_mean_zero (0 : ℂ →ₗ[ℂ] ℂ) (by simp) 1 φ 0 (by simp) (by simpa using h)

theorem test_polynomial_pair_complex :
    (Polynomial.derivative : Module.End ℂ (Polynomial ℂ)) * LinearMap.mulLeft ℂ Polynomial.X
      - LinearMap.mulLeft ℂ Polynomial.X * Polynomial.derivative = 1 := by
  apply LinearMap.ext
  intro p
  simp [Polynomial.derivative_mul]

/-- On complex polynomials `X²` has the number `2`, and its derivative has the number `1`. -/
theorem test_lowering_shifts :
    ((LinearMap.mulLeft ℂ Polynomial.X * Polynomial.derivative : Module.End ℂ (Polynomial ℂ)))
        (Polynomial.derivative (Polynomial.X ^ 2 : Polynomial ℂ))
      = (((2 : ℝ) : ℂ) - 1) • Polynomial.derivative (Polynomial.X ^ 2 : Polynomial ℂ) :=
  lowering_shifts_number _ _ test_polynomial_pair_complex (Polynomial.X ^ 2) 2 (by
    simp [Polynomial.smul_eq_C_mul]
    rw [show (Polynomial.C (2 : ℂ)) = 2 from rfl]
    ring)

open AbstractPhysics.AbstractStructure.Statistics in
/-- Equal weights on two levels are Gibbs weights at `β = 0`; the weights `(1/4, 3/4)` have an
entropy not greater. -/
theorem test_reservoir_gibbs :
    shannon (![1 / 4, 3 / 4] : Fin 2 → ℝ) - shannon (fun _ : Fin 2 => (1 / 2 : ℝ))
      ≤ 0 * ((∑ i : Fin 2, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i * (![0, 1] : Fin 2 → ℝ) i)
        - ∑ i : Fin 2, (1 / 2 : ℝ) * (![0, 1] : Fin 2 → ℝ) i) :=
  reservoir_gibbs_inequality (fun _ : Fin 2 => (1 / 2 : ℝ)) ![1 / 4, 3 / 4] ![0, 1] 0
    (Real.log 2) (fun _ => by norm_num)
    (fun _ => by rw [one_div, Real.log_inv]; ring) (by rw [Fin.sum_univ_two]; norm_num)
    (by intro i; fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)

open AbstractPhysics.AbstractStructure.Statistics in
/-- Fully correlated weights on two pairs: the joint entropy is at most the sum of those of the
parts. -/
theorem test_entropy_subadditive :
    ∑ i : Fin 2, ∑ j : Fin 2, Real.negMulLog (if i = j then (1 / 2 : ℝ) else 0)
      ≤ shannon (fun i : Fin 2 => ∑ j : Fin 2, if i = j then (1 / 2 : ℝ) else 0)
        + shannon (fun j : Fin 2 => ∑ i : Fin 2, if i = j then (1 / 2 : ℝ) else 0) :=
  entropy_subadditive (fun i j : Fin 2 => if i = j then (1 / 2 : ℝ) else 0)
    (fun i j => by split_ifs <;> norm_num) (by simp)

open AbstractPhysics.AbstractStructure.Statistics in
/-- The step that changes nothing: for the system weights `(1/4, 3/4)` and a reservoir of
equal weights, the hypotheses of the joint step hold by `entropy_of_product`. -/
theorem test_joint_step_entropy_heat :
    (0 : ℝ) * ((∑ j : Fin 2, (1 / 2 : ℝ) * (![0, 1] : Fin 2 → ℝ) j)
        - ∑ j : Fin 2, (∑ i : Fin 2, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i * (1 / 2 : ℝ))
          * (![0, 1] : Fin 2 → ℝ) j)
      ≤ shannon (fun i : Fin 2 => ∑ _j : Fin 2, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i * (1 / 2 : ℝ))
        - shannon (![1 / 4, 3 / 4] : Fin 2 → ℝ) :=
  (joint_step_entropy_heat (![1 / 4, 3 / 4] : Fin 2 → ℝ) (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] 0
    (Real.log 2) (fun i j => (![1 / 4, 3 / 4] : Fin 2 → ℝ) i * (1 / 2 : ℝ))
    (fun _ => by norm_num) (fun _ => by rw [one_div, Real.log_inv]; ring)
    (by rw [Fin.sum_univ_two]; norm_num)
    (fun i j => by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_two]; norm_num)
    (entropy_of_product (![1 / 4, 3 / 4] : Fin 2 → ℝ) (fun _ : Fin 2 => (1 / 2 : ℝ))
      (by rw [Fin.sum_univ_two]; norm_num) (by rw [Fin.sum_univ_two]; norm_num)).ge).1

theorem test_negMulLog_inequality :
    Real.negMulLog (1 / 4) + 1 / 4 * Real.log (1 / 2) ≤ 1 / 2 - 1 / 4 :=
  negMulLog_add_mul_log_le (1 / 4) (1 / 2) (by norm_num) (by norm_num) (fun _ => by norm_num)

/-- The response `r ^ √2` is not `r ^ 2`, written as a sum over the weights `1` and `2` with
coefficients `0` and `1`. -/
theorem test_sqrt_two_not_laurent :
    ¬ ∀ r : ℝ, 0 < r → r ^ (Real.sqrt 2)
      = ∑ k ∈ ({1, 2} : Finset ℤ), (if k = 2 then (1 : ℝ) else 0) * r ^ k :=
  sqrt_two_not_laurent {1, 2} (fun k => if k = 2 then (1 : ℝ) else 0)
    (fun i _ j _ => by by_cases hi : i = 2 <;> by_cases hj : j = 2 <;> simp [hi, hj]
                       <;> omega)
    (by simp)

theorem test_newtonian_estimate :
    |(1 + (1 : ℝ) / 10) * (2 * Real.sqrt (1 + 3)) - 2 * (1 + 3 / 2 + 1 / 10)|
      ≤ 2 * (|1 + (1 : ℝ) / 10| * (3 ^ 2 / 8) + |(1 : ℝ) / 10| * (3 / 2)) :=
  newtonian_energy_estimate 2 (1 / 10) 3 (by norm_num) (by norm_num)

/-- `5² = 3² + 1² · 4²`: the label `4` is below `5`. -/
theorem test_label_below_constant : |(1 : ℝ) * 4| < |(5 : ℝ)| :=
  label_below_constant 5 3 1 4 (by norm_num) (by norm_num)

/-- A rotation is unitary and not the identity: its weights have row sums one. -/
theorem test_rotation_unitary :
    (!![3 / 5, 4 / 5; -4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, map_ofNat] <;> norm_num

theorem test_unitary_weights_rotation (i : Fin 2) :
    ∑ j, Complex.normSq ((!![3 / 5, 4 / 5; -4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℂ) i j) = 1 :=
  (unitary_weights_doubly_stochastic _ test_rotation_unitary).1 i

/-- A sudden change by a rotation of the basis does not lower the entropy. -/
theorem test_sudden_change_rotation (p : Fin 2 → ℝ) (hp : ∀ a, 0 ≤ p a) :
    AbstractPhysics.AbstractStructure.Statistics.shannon p ≤
      AbstractPhysics.AbstractStructure.Statistics.shannon (fun b => ∑ a,
        Complex.normSq ((!![3 / 5, 4 / 5; -4 / 5, 3 / 5] : Matrix (Fin 2) (Fin 2) ℂ) b a) * p a) :=
  sudden_change_entropy _ test_rotation_unitary p hp

/-- The weights `(2/3, 1/3)` are Gibbs weights for the levels `(0, 1)` at `β = ln 2`. -/
theorem test_gibbs_two (j : Fin 2) :
    Real.log ((![2 / 3, 1 / 3] : Fin 2 → ℝ) j)
      = -Real.log 2 * (![0, 1] : Fin 2 → ℝ) j - Real.log (3 / 2) := by
  fin_cases j
  · change Real.log (2 / 3) = -Real.log 2 * 0 - Real.log (3 / 2)
    rw [show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, Real.log_inv]; ring
  · change Real.log (1 / 3) = -Real.log 2 * 1 - Real.log (3 / 2)
    rw [show (1 / 3 : ℝ) = (2 * (3 / 2))⁻¹ by norm_num, Real.log_inv,
      Real.log_mul (by norm_num) (by norm_num)]; ring

open AbstractPhysics.AbstractStructure.Statistics in
/-- The inequality of Gibbs at `β = ln 2`, against the weights `(1/4, 3/4)`. -/
theorem test_reservoir_gibbs_beta :
    shannon (![1 / 4, 3 / 4] : Fin 2 → ℝ) - shannon (![2 / 3, 1 / 3] : Fin 2 → ℝ)
      ≤ Real.log 2 * ((∑ i : Fin 2, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i * (![0, 1] : Fin 2 → ℝ) i)
        - ∑ i : Fin 2, (![2 / 3, 1 / 3] : Fin 2 → ℝ) i * (![0, 1] : Fin 2 → ℝ) i) :=
  reservoir_gibbs_inequality ![2 / 3, 1 / 3] ![1 / 4, 3 / 4] ![0, 1] (Real.log 2)
    (Real.log (3 / 2)) (by intro i; fin_cases i <;> norm_num) test_gibbs_two
    (by rw [Fin.sum_univ_two]; norm_num) (by intro i; fin_cases i <;> norm_num)
    (by rw [Fin.sum_univ_two]; norm_num)

open AbstractPhysics.AbstractStructure.Statistics in
/-- A step that moves weight: the exchange of the system and the reservoir, two levels each,
the system in the weights `(1/4, 3/4)`, the reservoir in Gibbs weights at `β = ln 2`. Both
inequalities of the joint step. -/
theorem test_joint_step_exchange (P' : Fin 2 → Fin 2 → ℝ)
    (hP' : ∀ i j, P' i j = ∑ y : Fin 2 × Fin 2,
      (if (i, j) = y.swap then (1 : ℝ) else 0)
        * ((![1 / 4, 3 / 4] : Fin 2 → ℝ) y.1 * (![2 / 3, 1 / 3] : Fin 2 → ℝ) y.2)) :
    Real.log 2 * ((∑ j, (![2 / 3, 1 / 3] : Fin 2 → ℝ) j * (![0, 1] : Fin 2 → ℝ) j)
        - ∑ j, (∑ i, P' i j) * (![0, 1] : Fin 2 → ℝ) j)
        ≤ shannon (fun i => ∑ j, P' i j) - shannon (![1 / 4, 3 / 4] : Fin 2 → ℝ) ∧
    shannon (fun j => ∑ i, P' i j) - shannon (![2 / 3, 1 / 3] : Fin 2 → ℝ)
        ≤ -(Real.log 2 * ((∑ j, (![2 / 3, 1 / 3] : Fin 2 → ℝ) j * (![0, 1] : Fin 2 → ℝ) j)
          - ∑ j, (∑ i, P' i j) * (![0, 1] : Fin 2 → ℝ) j)) :=
  joint_step_entropy_heat_of_matrix
    (fun x y : Fin 2 × Fin 2 => if x = y.swap then (1 : ℝ) else 0)
    (fun x y => by split_ifs <;> norm_num)
    (fun x => by
      rw [Finset.sum_eq_single x.swap (fun y _ hy => if_neg fun h => hy (by rw [h]; simp))
        (fun h => absurd (Finset.mem_univ _) h)]
      simp)
    (fun y => by
      rw [Finset.sum_eq_single y.swap (fun x _ hx => if_neg hx)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp)
    ![1 / 4, 3 / 4] (by intro i; fin_cases i <;> norm_num) (by rw [Fin.sum_univ_two]; norm_num)
    ![2 / 3, 1 / 3] ![0, 1] (Real.log 2) (Real.log (3 / 2))
    (by intro i; fin_cases i <;> norm_num) test_gibbs_two (by rw [Fin.sum_univ_two]; norm_num)
    P' hP'

/-- The momentum of the Lagrangian of chapter 2 on the line, for mass `2` at the rate `3`. -/
theorem test_newtonian_momentum (q : ℝ) :
    HasFDerivAt (fun w : ℝ => (2 : ℝ) / 2 * ‖w‖ ^ 2 - (5 : ℝ) * q)
      ((2 : ℝ) • innerSL ℝ (3 : ℝ)) 3 :=
  (newtonian_lagrangian_derivatives 2 (fun x : ℝ => (5 : ℝ) * x)
    ((5 : ℝ) • ContinuousLinearMap.id ℝ ℝ) q 3
    (by simpa using (hasFDerivAt_id q).const_mul (5 : ℝ))).1

/-- The equation of motion for the history `v(s) = 3 s` and mass `2`, with the force `6`. -/
theorem test_newtonian_equation_force (t : ℝ) : (2 : ℝ) • (3 : ℝ) = -(-6 : ℝ) :=
  newtonian_equation 2 (fun s : ℝ => (3 : ℝ) * s) 3 (-6) t (test_history t) (by
    have h := ((hasDerivAt_id t).const_mul (3 : ℝ)).const_mul (2 : ℝ)
    convert h using 1
    · ext s; simp
    · norm_num)

theorem test_label_bound : |(1 : ℝ) ^ 2 * 4 / 5| < 1 :=
  label_bound 5 3 1 4 (by norm_num) (by norm_num) (by norm_num)

theorem test_work_bound : (5 : ℝ) - 1 / 2 * 3 ≤ 5 - 1 :=
  work_bound_of_heat_bound 2 1 3 5 (by norm_num) (by norm_num)

/-- The change of coordinate `s = 2 u` with `h = 1`: the coefficient becomes `4`, and the
integral of `1` against `√h` over `[0, 1]` in `u` is that over `[0, 2]` in `s`. -/
theorem test_scale_measure_invariant :
    ∫ u in (0 : ℝ)..1, (1 : ℝ) * Real.sqrt (1 * (2 : ℝ) ^ 2)
      = ∫ s in (2 * 0 : ℝ)..(2 * 1), (1 : ℝ) * Real.sqrt 1 :=
  scale_measure_invariant (fun _ => 1) (fun _ => 1) (fun u => 2 * u) (fun _ => 2) 0 1
    (fun x _ => by simpa using (hasDerivAt_id x).const_mul (2 : ℝ)) continuousOn_const
    (fun _ _ => by norm_num) continuous_const

/-- The change of coordinate of the paper, `s = u²` on `[0, 1]`, with `h = 1`. -/
theorem test_scale_measure_square :
    ∫ u in (0 : ℝ)..1, (1 : ℝ) * Real.sqrt (1 * (2 * u) ^ 2)
      = ∫ s in ((0 : ℝ) ^ 2)..((1 : ℝ) ^ 2), (1 : ℝ) * Real.sqrt 1 :=
  scale_measure_invariant (fun _ => 1) (fun _ => 1) (fun u => u ^ 2) (fun u => 2 * u) 0 1
    (fun x _ => by simpa using hasDerivAt_pow 2 x) (by fun_prop)
    (fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx
      linarith [hx.1]) continuous_const

/-- Equal masses `2`, field `3`: the body falls with `a = 3`. -/
theorem test_free_fall : (2 : ℝ) = 2 ↔ (3 : ℝ) = 3 :=
  (free_fall_instance 2 2 3 3 (by norm_num) (by norm_num) (by norm_num)).2

/-- Unequal masses `2` and `4`, field `3`: the acceleration `6` is not `3`. -/
theorem test_free_fall_unequal : ¬ ((6 : ℝ) = 3) := fun h =>
  absurd ((free_fall_instance 2 4 3 6 (by norm_num) (by norm_num) (by norm_num)).2.mpr h)
    (by norm_num)

/-- Two matrices of size two: their commutator has trace zero and is not the identity. -/
theorem test_commutator_trace :
    ((!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 0; 1, 0]
        - !![0, 0; 1, 0] * !![0, 1; 0, 0]).trace = 0 :=
  (commutator_trace_zero_ne_one _ _).1

/-- Two reservoirs and two levels. -/
theorem test_heat_several (pdot : Fin 2 → Fin 2 → ℝ) :
    ∑ i : Fin 2, (∑ r : Fin 2, pdot r i) * (![0, 1] : Fin 2 → ℝ) i
      = ∑ r : Fin 2, ∑ i : Fin 2, pdot r i * (![0, 1] : Fin 2 → ℝ) i :=
  heat_rate_several_reservoirs ![0, 1] pdot

end PhaseOneTest
