import Mathlib
import AbstractPhysics.AbstractStructure.Statistics.LevelMoments

/-!
# Arithmetic local values

Node of the theory: `AbstractStructure.DiscreteAndContinuous`.
-/

namespace AbstractPhysics.AbstractStructure.DiscreteAndContinuous

open AbstractPhysics.AbstractStructure.Statistics

section

open Finset

variable {ι : Type*}

/-- The arithmetic side. For levels `a i` (here `(N + k_i) log p`, one for each basis vector) the local
value is `log ∑ exp (−u a i)` and the loss is `log d` less it. Its rate at `u` is the mean of the levels
in the weights `exp (−u a i)`; in particular at `u = 0` it is their plain mean. -/
theorem loss_rate (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ) (u : ℝ) :
    HasDerivAt (fun x => Real.log (s.card : ℝ) - Real.log (levelMoment s a 0 x))
      (levelMoment s a 1 u / levelMoment s a 0 u) u := by
  have h := (finite_levels_assembled s hs a u).2.1
  have := (hasDerivAt_const u (Real.log (s.card : ℝ))).sub h
  convert this using 1
  ring

/-- The rate of the loss has itself the rate minus the variance of the levels: the loss is concave, and
its second rate at nought is minus the plain variance. -/
theorem loss_second_rate (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ) (u : ℝ) :
    HasDerivAt (fun x => levelMoment s a 1 x / levelMoment s a 0 x)
      (-(levelMoment s a 2 u / levelMoment s a 0 u - (levelMoment s a 1 u / levelMoment s a 0 u) ^ 2)) u ∧
    0 ≤ levelMoment s a 2 u / levelMoment s a 0 u - (levelMoment s a 1 u / levelMoment s a 0 u) ^ 2 :=
  ⟨(finite_levels_assembled s hs a u).2.2.1, (finite_levels_assembled s hs a u).2.2.2.2⟩

/-- At `u = 0` the moments are plain sums: the count, the sum of the levels, the sum of their squares. -/
theorem level_moments_at_zero (s : Finset ι) (a : ι → ℝ) :
    levelMoment s a 0 0 = s.card ∧ levelMoment s a 1 0 = ∑ i ∈ s, a i
      ∧ levelMoment s a 2 0 = ∑ i ∈ s, a i ^ 2 := by
  simp [levelMoment]

/-- The joint identification: for levels `(N + k_i) c` (with `c = log p ≠ 0`), the second moment of the
weights (the geometric reading) less the square of the mean weight (the arithmetic slope over `c`, less
the shift `N`) is the variance of the levels over `c²` (minus the second arithmetic rate over `c²`). -/
theorem joint_identification (s : Finset ι) (hs : s.Nonempty) (k : ι → ℝ) (N c : ℝ) (hc : c ≠ 0) :
    (∑ i ∈ s, k i ^ 2) / s.card
        - ((∑ i ∈ s, (N + k i) * c) / s.card / c - N) ^ 2
      = ((∑ i ∈ s, ((N + k i) * c) ^ 2) / s.card - ((∑ i ∈ s, (N + k i) * c) / s.card) ^ 2) / c ^ 2 := by
  have hd : (s.card : ℝ) ≠ 0 := by
    have := Finset.card_pos.mpr hs
    exact_mod_cast this.ne'
  have e1 : ∑ i ∈ s, (N + k i) * c = c * (N * s.card + ∑ i ∈ s, k i) := by
    simp only [add_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
    ring
  have e2 : ∑ i ∈ s, ((N + k i) * c) ^ 2
      = c ^ 2 * (N ^ 2 * s.card + 2 * N * ∑ i ∈ s, k i + ∑ i ∈ s, k i ^ 2) := by
    have : ∀ i ∈ s, ((N + k i) * c) ^ 2 = c ^ 2 * N ^ 2 + c ^ 2 * (2 * N) * k i + c ^ 2 * k i ^ 2 :=
      fun i _ => by ring
    rw [Finset.sum_congr rfl this]
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  rw [e1, e2]
  field_simp
  ring

end

end AbstractPhysics.AbstractStructure.DiscreteAndContinuous

namespace AbstractPhysics.AbstractStructure.DiscreteAndContinuous

open AbstractPhysics.AbstractStructure.Statistics

section

open Finset

/-- The determinant of the relative action less the identity, for eigenvalues `e^η` and `e^{−η}`. -/
theorem relative_action_determinant (η : ℝ) :
    (Real.exp η - 1) * (Real.exp (-η) - 1) = -(4 * Real.sinh (η / 2) ^ 2) := by
  have h1 : Real.exp η = Real.exp (η / 2) * Real.exp (η / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-η) = Real.exp (-(η / 2)) * Real.exp (-(η / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (η / 2) * Real.exp (-(η / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [Real.sinh_eq, h1, h2]
  nlinarith [h3]

/-- The inversion: from the half logarithm `S` of the absolute determinant of `h (M − I)` the parameter of
the action is `2 arsinh (e^S / (2h))`, for `η ≥ 0` and a positive denominator `h`. -/
theorem relative_action_inversion (η h S : ℝ) (hη : 0 ≤ η) (hh : 0 < h)
    (hS : Real.exp (2 * S) = h ^ 2 * (4 * Real.sinh (η / 2) ^ 2)) :
    η = 2 * Real.arsinh (Real.exp S / (2 * h)) := by
  have hs : 0 ≤ Real.sinh (η / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
  have e : Real.exp S = 2 * h * Real.sinh (η / 2) := by
    have h2 : Real.exp S ^ 2 = (2 * h * Real.sinh (η / 2)) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      push_cast
      rw [hS]
      ring
    have hpos : 0 ≤ 2 * h * Real.sinh (η / 2) := by positivity
    nlinarith [Real.exp_pos S, sq_nonneg (Real.exp S - 2 * h * Real.sinh (η / 2)),
      sq_nonneg (Real.exp S + 2 * h * Real.sinh (η / 2))]
  have : Real.exp S / (2 * h) = Real.sinh (η / 2) := by
    rw [e]
    field_simp
  rw [this, Real.arsinh_sinh]
  ring

/-- The answer does not depend on the denominator: replacing `h` by `k h` adds `log k` to `S`. -/
theorem denominator_independent (S h k : ℝ) (hk : 0 < k) (hh : 0 < h) :
    Real.exp (S + Real.log k) / (2 * (k * h)) = Real.exp S / (2 * h) := by
  rw [Real.exp_add, Real.exp_log hk]
  field_simp

/-- The form without a limit: from the two readings `y₁ = z₁ + z₂` and `y₂ = z₁² + z₂²` the product is
`(y₁² − y₂) / 2`. -/
theorem two_readings_product (z₁ z₂ : ℝ) : ((z₁ + z₂) ^ 2 - (z₁ ^ 2 + z₂ ^ 2)) / 2 = z₁ * z₂ := by
  ring

/-- The worked example: `h (M − I) = diag (3, −2)` for `M = diag (3/2, 2/3)`, `h = 6`, is carried by two
whole-number matrices of determinants one and minus one to `diag (1, 6)`: its factors are one and six. -/
theorem worked_example_factors :
    (!![-1, -1; -2, -3] : Matrix (Fin 2) (Fin 2) ℤ) * !![3, 0; 0, -2] * !![-1, 2; -1, 3] = !![1, 0; 0, 6]
      ∧ (!![-1, -1; -2, -3] : Matrix (Fin 2) (Fin 2) ℤ).det = 1
      ∧ (!![-1, 2; -1, 3] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by
  refine ⟨by decide, by decide, by decide⟩

/-- And the inversion on it: with `S = (log 6) / 2` and `h = 6`, `e^S / (2h)` is `sinh ((log (3/2)) / 2)`. -/
theorem worked_example_value :
    Real.exp (Real.log 6 / 2) / (2 * 6) = Real.sinh (Real.log (3 / 2) / 2) := by
  have h6 : Real.exp (Real.log 6 / 2) = Real.sqrt 6 := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
    ring_nf
  have h32 : Real.exp (Real.log (3 / 2) / 2) = Real.sqrt (3 / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num)]
    ring_nf
  have hneg : Real.exp (-(Real.log (3 / 2) / 2)) = (Real.sqrt (3 / 2))⁻¹ := by
    rw [Real.exp_neg, h32]
  rw [Real.sinh_eq, h6, h32, hneg]
  have hs6 : Real.sqrt 6 = 2 * Real.sqrt (3 / 2) := by
    have : (6 : ℝ) = 2 ^ 2 * (3 / 2) := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hpos : 0 < Real.sqrt (3 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hsq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  rw [hs6]
  field_simp
  nlinarith [hsq]

end

end AbstractPhysics.AbstractStructure.DiscreteAndContinuous

namespace AbstractPhysics.AbstractStructure.DiscreteAndContinuous

open AbstractPhysics.AbstractStructure.Statistics

section

open Finset

variable {ι : Type*}

/-- The geometric side, exactly: in a basis adapted to the weights and orthonormal, the squared distance
of `F (e^{σ+δ})` and `F (e^σ)` is the sum over the basis vectors of `e^{2 k σ} (e^{k δ} − 1)²`. Weight
nought contributes nothing. -/
theorem geometric_reading_exact (s : Finset ι) (k : ι → ℝ) (σ δ : ℝ) :
    ∑ i ∈ s, (Real.exp (k i * (σ + δ)) - Real.exp (k i * σ)) ^ 2
      = ∑ i ∈ s, Real.exp (2 * k i * σ) * (Real.exp (k i * δ) - 1) ^ 2 := by
  apply Finset.sum_congr rfl
  intro i _
  have e1 : Real.exp (k i * (σ + δ)) = Real.exp (k i * σ) * Real.exp (k i * δ) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (2 * k i * σ) = Real.exp (k i * σ) * Real.exp (k i * σ) := by
    rw [← Real.exp_add]; ring_nf
  rw [e1, e2]
  ring

/-- Its small-displacement rate: `e^{k δ} − 1` has the rate `k` at `δ = 0`, so each term over `δ²` tends
to `k² e^{2 k σ}`. -/
theorem geometric_reading_rate (k : ℝ) : HasDerivAt (fun δ : ℝ => Real.exp (k * δ) - 1) k 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul k).exp.sub_const 1
  simpa using h

end

end AbstractPhysics.AbstractStructure.DiscreteAndContinuous

namespace AbstractPhysics.AbstractStructure.DiscreteAndContinuous

open AbstractPhysics.AbstractStructure.Statistics

section

open Finset

/-- Multiplication on the left by a whole-number matrix of determinant one keeps the determinant of the
difference: the product of the two factors is read from the relative action. -/
theorem unimodular_keeps_determinant (U T : Matrix (Fin 2) (Fin 2) ℤ) (hU : U.det = 1) :
    (U * T).det = T.det := by
  rw [Matrix.det_mul, hU, one_mul]

end

end AbstractPhysics.AbstractStructure.DiscreteAndContinuous

namespace AbstractPhysics.AbstractStructure.DiscreteAndContinuous

open AbstractPhysics.AbstractStructure.Statistics

section

open Finset

variable {ι : Type*}

/-- The equality case of the joint identification, one half: where two of the levels differ the variance
at `u = 0` is positive (the earlier `AbstractPhysics.AbstractStructure.Statistics.variance_pos`, read at nought as plain sums). -/
theorem joint_variance_pos (s : Finset ι) (a : ι → ℝ) (h : ∃ i ∈ s, ∃ j ∈ s, a i ≠ a j) :
    0 < (∑ i ∈ s, a i ^ 2) / s.card - ((∑ i ∈ s, a i) / s.card) ^ 2 := by
  have hv := AbstractPhysics.AbstractStructure.Statistics.variance_pos s a 0 h
  obtain ⟨h0, h1, h2⟩ := level_moments_at_zero s a
  rwa [h0, h1, h2] at hv

/-- The other half: where all the levels are equal the variance is nought. -/
theorem joint_variance_zero (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ) (c : ℝ)
    (h : ∀ i ∈ s, a i = c) :
    (∑ i ∈ s, a i ^ 2) / s.card - ((∑ i ∈ s, a i) / s.card) ^ 2 = 0 := by
  have hd : (s.card : ℝ) ≠ 0 := by
    have := Finset.card_pos.mpr hs
    exact_mod_cast this.ne'
  have e1 : ∑ i ∈ s, a i ^ 2 = s.card * c ^ 2 := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [h i hi]), Finset.sum_const, nsmul_eq_mul]
  have e2 : ∑ i ∈ s, a i = s.card * c := by
    rw [Finset.sum_congr rfl (fun i hi => h i hi), Finset.sum_const, nsmul_eq_mul]
  rw [e1, e2]
  field_simp
  ring

/-- The inversion for a parameter of either sign: it gives the magnitude. -/
theorem relative_action_inversion_abs (η h S : ℝ) (hh : 0 < h)
    (hS : Real.exp (2 * S) = h ^ 2 * (4 * Real.sinh (η / 2) ^ 2)) :
    |η| = 2 * Real.arsinh (Real.exp S / (2 * h)) := by
  apply relative_action_inversion |η| h S (abs_nonneg η) hh
  rw [hS]
  rcases abs_cases η with ⟨e, _⟩ | ⟨e, _⟩
  · rw [e]
  · rw [e, neg_div, Real.sinh_neg, neg_sq]

/-- For a real matrix of dimension two and determinant one, the determinant of `h (M − 1)` is
`h² (2 − tr M)`: the two Smith factors enter the inversion only through the trace of the relative
action. -/
theorem relative_action_matrix_determinant (M : Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ) (hM : M.det = 1) :
    (h • (M - 1)).det = h ^ 2 * (2 - M.trace) := by
  rw [Matrix.det_fin_two] at hM ⊢
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq, smul_eq_mul, Matrix.trace_fin_two,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)]
  linear_combination h ^ 2 * hM

/-- With reciprocal positive eigenvalues `e^η`, `e^{−η}` (trace `e^η + e^{−η}`, larger than two for
`η ≠ 0`) this is `−4 h² sinh² (η/2)`. -/
theorem relative_action_matrix_sinh (M : Matrix (Fin 2) (Fin 2) ℝ) (h η : ℝ) (hM : M.det = 1)
    (ht : M.trace = Real.exp η + Real.exp (-η)) :
    (h • (M - 1)).det = -(h ^ 2 * (4 * Real.sinh (η / 2) ^ 2)) := by
  rw [relative_action_matrix_determinant M h hM, ht]
  have := relative_action_determinant η
  have e : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
  linear_combination h ^ 2 * this - h ^ 2 * e

/-- Outside the setting the formula has no meaning: the quarter turn has determinant one, trace nought
and no real eigenvalue, and the determinant of its difference from the identity is two. -/
theorem quarter_turn_outside :
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 ∧
    ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) - 1).det = 2 ∧
    (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Multiplication on the left by a whole-number matrix with determinant one or minus one, in any
dimension, keeps the absolute value of the determinant. -/
theorem unimodular_keeps_abs_determinant {n : Type*} [Fintype n] [DecidableEq n]
    (U T : Matrix n n ℤ) (hU : IsUnit U.det) : |(U * T).det| = |T.det| := by
  rw [Matrix.det_mul, abs_mul]
  rcases Int.isUnit_iff.mp hU with h | h <;> simp [h]

/-- And it keeps the common divisors of the entries: with a whole-number inverse `V`, a whole number
divides every entry of `U T` exactly when it divides every entry of `T`. -/
theorem common_divisor_iff {n : Type*} [Fintype n] [DecidableEq n] (U V T : Matrix n n ℤ)
    (hVU : V * U = 1) (g : ℤ) :
    (∀ i j, g ∣ (U * T) i j) ↔ ∀ i j, g ∣ T i j := by
  constructor
  · intro h i j
    have e : T = V * (U * T) := by rw [← Matrix.mul_assoc, hVU, Matrix.one_mul]
    rw [e, Matrix.mul_apply]
    exact Finset.dvd_sum (fun k _ => Dvd.dvd.mul_left (h k j) _)
  · intro h i j
    rw [Matrix.mul_apply]
    exact Finset.dvd_sum (fun k _ => Dvd.dvd.mul_left (h k j) _)

end

end AbstractPhysics.AbstractStructure.DiscreteAndContinuous
