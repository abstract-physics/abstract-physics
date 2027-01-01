import Mathlib

/-!
# Scale compatibility

Node of the theory: `AbstractStructure.Variation`.
-/

namespace AbstractPhysics.AbstractStructure.Variation

section

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

theorem transport_compose (Fb Fc Fai Fbi : Matrix n n R) (hb : Fbi * Fb = 1) :
    (Fc * Fbi) * (Fb * Fai) = Fc * Fai := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Fbi, hb, Matrix.one_mul]

theorem transport_compatible (Fav Fbu Fbv Faui Favi Fbui : Matrix n n R) (hb : Fbui * Fbu = 1)
    (ha : Favi * Fav = 1) :
    (Fbv * Fbui) * (Fbu * Faui) = (Fbv * Favi) * (Fav * Faui) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Fbui, hb, Matrix.one_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Favi, ha, Matrix.one_mul]

/-- With `F_b = M F_a`: the generator `F_b' F_b⁻¹`. -/
theorem transported_generator (M dM Fa dFa Fai Mi : Matrix n n R) (ha : Fa * Fai = 1) :
    (dM * Fa + M * dFa) * (Fai * Mi) = dM * Mi + M * (dFa * Fai) * Mi := by
  rw [Matrix.add_mul, Matrix.mul_assoc dM, ← Matrix.mul_assoc Fa, ha, Matrix.one_mul]
  simp only [Matrix.mul_assoc]

/-- With `F_b = M F_a`: the source `F_b'' F_b⁻¹`. -/
theorem transported_source (M dM ddM Fa dFa ddFa Fai Mi : Matrix n n R) (ha : Fa * Fai = 1) :
    (ddM * Fa + (2 : R) • (dM * dFa) + M * ddFa) * (Fai * Mi)
      = (ddM + (2 : R) • (dM * (dFa * Fai)) + M * (ddFa * Fai)) * Mi := by
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc ddM,
    ← Matrix.mul_assoc Fa, ha, Matrix.one_mul]
  simp only [Matrix.mul_assoc, Matrix.smul_mul]

/-- The derivative of the inverse from the product rule: if `F⁻¹ F = 1`, `F F⁻¹ = 1` and
`(F⁻¹)' F + F⁻¹ F' = 0`, then `(F⁻¹)' = −F⁻¹ F' F⁻¹`. -/
theorem derivative_of_inverse (F dF Fi dFi : Matrix n n R) (h2 : F * Fi = 1)
    (hd : dFi * F + Fi * dF = 0) : dFi = -(Fi * dF * Fi) := by
  have e : dFi * F = -(Fi * dF) := eq_neg_of_add_eq_zero_left hd
  calc dFi = dFi * (F * Fi) := by rw [h2, Matrix.mul_one]
    _ = (dFi * F) * Fi := by rw [Matrix.mul_assoc]
    _ = -(Fi * dF * Fi) := by rw [e, Matrix.neg_mul]

/-- Equality of mixed derivatives (a cancellation once the mixed derivative is one symbol `Flt` and the
derivative of the inverse is written out; `derivative_of_inverse` supplies that rule): with `X_t = F_t F⁻¹`, `X_λ = F_λ F⁻¹` and the derivative of the inverse
`−F⁻¹ F' F⁻¹`, the difference `∂_λ X_t − ∂_t X_λ` is the commutator `[X_λ, X_t]`. -/
theorem compatibility_of_generators (Ft Fl Flt Fi : Matrix n n R) :
    (Flt * Fi - Ft * (Fi * Fl * Fi)) - (Flt * Fi - Fl * (Fi * Ft * Fi))
      = (Fl * Fi) * (Ft * Fi) - (Ft * Fi) * (Fl * Fi) := by
  simp only [Matrix.mul_assoc]
  abel

theorem commutator_symmetric_is_skew (S T : Matrix n n R) (hS : Sᵀ = S) (hT : Tᵀ = T) :
    (S * T - T * S)ᵀ = -(S * T - T * S) := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hS, hT]
  abel

theorem commutator_skew_symmetric_is_symmetric (W S : Matrix n n R) (hW : Wᵀ = -W) (hS : Sᵀ = S) :
    (W * S - S * W)ᵀ = W * S - S * W := by
  rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, hS, hW]
  simp only [Matrix.mul_neg, Matrix.neg_mul]
  abel

theorem commutator_scalar (h : R) (S : Matrix n n R) :
    (h • (1 : Matrix n n R)) * S - S * (h • (1 : Matrix n n R)) = 0 := by
  simp

/-- The worked frame: the skew part of `X_t` (half of `X_t` less its transpose, the transpose written out). -/
theorem worked_frame_skew_part (lam : ℝ) :
    (1 / 2 : ℝ) • ((!![0, Real.exp (2 * lam); Real.exp (-(2 * lam)), 0] : Matrix (Fin 2) (Fin 2) ℝ)
        - (!![0, Real.exp (-(2 * lam)); Real.exp (2 * lam), 0] : Matrix (Fin 2) (Fin 2) ℝ))
      = Real.sinh (2 * lam) • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.sinh_eq] <;> ring

theorem worked_frame_bracket :
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] - !![0, 1; 1, 0] * !![1, 0; 0, -1]
      = (2 : ℝ) • (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

theorem rates_at_log_two :
    Real.sinh (2 * Real.log 2) = 15 / 8 ∧ Real.tanh (Real.log 2) = 3 / 5 := by
  have h2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
  have h4 : Real.exp (2 * Real.log 2) = 4 := by
    rw [two_mul, Real.exp_add, h2]; norm_num
  have hm2 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, h2]; norm_num
  have hm4 : Real.exp (-(2 * Real.log 2)) = 1 / 4 := by rw [Real.exp_neg, h4]; norm_num
  constructor
  · rw [Real.sinh_eq, h4, hm4]; norm_num
  · rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h2, hm2]; norm_num

theorem ratio_of_squares :
    Real.sinh (2 * Real.log 2) ^ 2 / Real.tanh (Real.log 2) ^ 2 = 625 / 64 := by
  rw [rates_at_log_two.1, rates_at_log_two.2]
  norm_num

/-- Opposite scan rates through the same event: half-sum and half-difference. -/
theorem opposite_scans (Wt Wl : Matrix n n ℝ) (v : ℝ) (hv : v ≠ 0) :
    (1 / 2 : ℝ) • ((Wt + v • Wl) + (Wt - v • Wl)) = Wt
      ∧ (1 / (2 * v)) • ((Wt + v • Wl) - (Wt - v • Wl)) = Wl := by
  constructor
  · ext i j
    simp
    ring
  · ext i j
    simp
    field_simp
    ring

/-- R5: the mixed term from two opposite scans, `Q(v) = c |ω_t + v ω_λ|²`. -/
theorem scan_mixed_term (c v : ℝ) (wt wl : Fin 3 → ℝ) :
    c * ((wt + v • wl) ⬝ᵥ (wt + v • wl)) - c * ((wt - v • wl) ⬝ᵥ (wt - v • wl))
      = 4 * c * v * (wt ⬝ᵥ wl) := by
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- R5: the pure scale term from three scans. -/
theorem scan_scale_term (c v : ℝ) (wt wl : Fin 3 → ℝ) :
    c * ((wt + v • wl) ⬝ᵥ (wt + v • wl)) + c * ((wt - v • wl) ⬝ᵥ (wt - v • wl)) - 2 * (c * (wt ⬝ᵥ wt))
      = 2 * c * v ^ 2 * (wl ⬝ᵥ wl) := by
  simp [dotProduct, Fin.sum_univ_three]
  ring

end

end AbstractPhysics.AbstractStructure.Variation
