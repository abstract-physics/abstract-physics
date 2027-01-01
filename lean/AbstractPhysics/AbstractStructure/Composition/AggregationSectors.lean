import Mathlib

/-!
# Aggregation sectors

Node of the theory: `AbstractStructure.Composition`.
-/

namespace AbstractPhysics.AbstractStructure.Composition

section

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem block_bracket (A1 A2 A3 B1 B2 B3 : Matrix n n ℂ) (hA : A1 * A2 - A2 * A1 = Complex.I • A3)
    (hB : B1 * B2 - B2 * B1 = Complex.I • B3) (h12 : A1 * B2 = B2 * A1) (h21 : A2 * B1 = B1 * A2) :
    (A1 + B1) * (A2 + B2) - (A2 + B2) * (A1 + B1) = Complex.I • (A3 + B3) := by
  rw [smul_add, ← hA, ← hB]
  simp only [Matrix.add_mul, Matrix.mul_add]
  rw [h12, h21]
  abel

theorem block_second_moment {R : Type*} [CommRing R] (A B : Fin 3 → Matrix n n R)
    (h : ∀ i, A i * B i = B i * A i) :
    ∑ i, (A i + B i) * (A i + B i)
      = ∑ i, A i * A i + ∑ i, B i * B i + (2 : R) • ∑ i, A i * B i := by
  have e : ∀ i, (A i + B i) * (A i + B i) = A i * A i + B i * B i + (A i * B i + A i * B i) := by
    intro i
    simp only [Matrix.add_mul, Matrix.mul_add]
    rw [← h i]
    abel
  simp only [e, Finset.sum_add_distrib, two_smul]

theorem aligned_value (N : ℚ) :
    3 * N / 4 + N * (N - 1) / 4 = N * (N + 2) / 4 ∧ N * (N + 2) / 4 = (N / 2) * (N / 2 + 1) := by
  constructor <;> ring

theorem weight_rate (H ρ P : Matrix n n ℂ) :
    (((-Complex.I) • (H * ρ - ρ * H)) * P).trace = Complex.I * (ρ * (H * P - P * H)).trace := by
  rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.trace_sub]
  have e1 : (H * ρ * P).trace = (ρ * (P * H)).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have e2 : (ρ * H * P).trace = (ρ * (H * P)).trace := by rw [Matrix.mul_assoc]
  rw [e1, e2, smul_eq_mul]
  ring

theorem common_rotation_keeps_weight (U ρ P : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hc : U * P = P * U) :
    (U * ρ * Uᴴ * P).trace = (ρ * P).trace := by
  have hc' : Uᴴ * P * U = P := by
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  calc (U * ρ * Uᴴ * P).trace = (U * (ρ * Uᴴ * P)).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ * Uᴴ * P * U).trace := by rw [Matrix.trace_mul_comm]
    _ = (ρ * (Uᴴ * P * U)).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ * P).trace := by rw [hc']

/-- Two candidates: the polynomial is one at the chosen value and nought at the other. -/
theorem interpolation_two (c0 c1 : ℚ) (h : c0 ≠ c1) :
    (c0 - c1) / (c0 - c1) = 1 ∧ (c1 - c1) / (c0 - c1) = 0 := by
  constructor
  · exact div_self (sub_ne_zero.mpr h)
  · simp

/-- The interpolation as an identity of operators, for two candidates: if `(C − c₀)(C − c₁) = 0` with
`c₀ ≠ c₁`, then `P₀ = (c₀ − c₁)⁻¹ (C − c₁)` is a projection on which `C` has the value `c₀`. -/
theorem interpolation_projector {K : Type*} [Field K] (C : Matrix n n K) (c0 c1 : K) (h : c0 ≠ c1)
    (hC : (C - c0 • (1 : Matrix n n K)) * (C - c1 • (1 : Matrix n n K)) = 0) :
    C * ((c0 - c1)⁻¹ • (C - c1 • (1 : Matrix n n K))) = c0 • ((c0 - c1)⁻¹ • (C - c1 • (1 : Matrix n n K)))
      ∧ ((c0 - c1)⁻¹ • (C - c1 • (1 : Matrix n n K))) * ((c0 - c1)⁻¹ • (C - c1 • (1 : Matrix n n K)))
          = (c0 - c1)⁻¹ • (C - c1 • (1 : Matrix n n K)) := by
  have hd : c0 - c1 ≠ 0 := sub_ne_zero.mpr h
  have e1 : C * (C - c1 • (1 : Matrix n n K)) = c0 • (C - c1 • (1 : Matrix n n K)) := by
    have : (C - c0 • (1 : Matrix n n K)) * (C - c1 • (1 : Matrix n n K))
        = C * (C - c1 • (1 : Matrix n n K)) - c0 • (C - c1 • (1 : Matrix n n K)) := by
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
    rw [this] at hC
    exact sub_eq_zero.mp hC
  constructor
  · rw [Matrix.mul_smul, e1, smul_comm]
  · have e2 : (C - c1 • (1 : Matrix n n K)) * (C - c1 • (1 : Matrix n n K))
        = (c0 - c1) • (C - c1 • (1 : Matrix n n K)) := by
      rw [Matrix.sub_mul, e1, Matrix.smul_mul, Matrix.one_mul, sub_smul]
    rw [Matrix.smul_mul, Matrix.mul_smul, e2, smul_smul, smul_smul]
    congr 1
    field_simp

theorem chord_of_state (S U : Matrix n n ℂ) (hS : Sᴴ = S) (hU : Uᴴ * U = 1) :
    ((S - U * S)ᴴ * (S - U * S)).trace
      = 2 * (S * S).trace - (S * S * U).trace - (S * S * Uᴴ).trace := by
  have e : (S - U * S)ᴴ * (S - U * S) = S * S - S * (U * S) - S * Uᴴ * S + S * (Uᴴ * U) * S := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hS]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [e, hU, Matrix.mul_one]
  simp only [Matrix.trace_add, Matrix.trace_sub]
  have t1 : (S * (U * S)).trace = (S * S * U).trace := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have t2 : (S * Uᴴ * S).trace = (S * S * Uᴴ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  rw [t1, t2]
  ring

theorem weight_two_spins (p0 p1 B : ℚ) (h1 : 1 - B / 2 = p0 - p1 / 3) (h2 : p0 + p1 = 1) :
    p1 = 3 * B / 8 := by
  linarith

theorem example_second_moment (δ : ℝ) : 2 * Real.sin (δ / 2) ^ 2 = 1 - Real.cos δ := by
  have h := Real.cos_sq_add_sin_sq (δ / 2)
  have h2 := Real.cos_two_mul (δ / 2)
  have e : 2 * (δ / 2) = δ := by ring
  rw [e] at h2
  nlinarith [h, h2]

theorem paired_values :
    (4 : ℚ) / 3 * (225 / 64) = 75 / 16 ∧ (4 : ℚ) / 3 * (9 / 25) = 12 / 25
      ∧ ((75 : ℚ) / 16) / (12 / 25) = 625 / 64 := by
  norm_num

theorem direct_sum_exceeds_average (ℓ q1 q2 p : ℝ) (hl : 0 < ℓ) (h1 : 1 ≤ q1) (h2 : 1 ≤ q2) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    p * (ℓ * Real.log q1) + (1 - p) * (ℓ * Real.log q2) < ℓ * Real.log (q1 + q2) := by
  have a1 : Real.log q1 < Real.log (q1 + q2) := Real.log_lt_log (by linarith) (by linarith)
  have a2 : Real.log q2 < Real.log (q1 + q2) := Real.log_lt_log (by linarith) (by linarith)
  have b1 : ℓ * Real.log q1 < ℓ * Real.log (q1 + q2) := mul_lt_mul_of_pos_left a1 hl
  have b2 : ℓ * Real.log q2 < ℓ * Real.log (q1 + q2) := mul_lt_mul_of_pos_left a2 hl
  rcases eq_or_lt_of_le hp0 with h | h
  · rw [← h]; linarith
  · nlinarith

end

end AbstractPhysics.AbstractStructure.Composition
