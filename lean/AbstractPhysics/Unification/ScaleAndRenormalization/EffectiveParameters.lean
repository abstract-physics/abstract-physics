import Mathlib
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Readouts

/-!
# Effective parameters

Node of the theory: `Unification.ScaleAndRenormalization`.
-/

namespace AbstractPhysics.Unification.ScaleAndRenormalization

open AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Matrix

/-- The change over a scale interval `s` of `y = 1 / k` (the square of the width) for drift `c ≠ 0` and
diffusion `D`: `y ↦ e^{2cs} y + (D/c)(e^{2cs} − 1)`. -/
noncomputable def parameterStep (c D s y : ℝ) : ℝ :=
  Real.exp (2 * c * s) * y + D / c * (Real.exp (2 * c * s) - 1)

/-- Two successive changes are the direct change over the sum of the intervals. -/
theorem parameter_step_composes (c D s u y : ℝ) :
    parameterStep c D u (parameterStep c D s y) = parameterStep c D (s + u) y := by
  unfold parameterStep
  have e : Real.exp (2 * c * (s + u)) = Real.exp (2 * c * s) * Real.exp (2 * c * u) := by
    rw [← Real.exp_add]
    ring_nf
  rw [e]
  ring

/-- Without drift the change is `y ↦ y + 2 D s`, and it composes. -/
theorem parameter_step_zero_drift (D s u y : ℝ) : (y + 2 * D * s) + 2 * D * u = y + 2 * D * (s + u) := by
  ring

/-- The parameter `k` of the weight `exp (−k x² / 2)` after aggregation over `s` with unit drift:
`k ↦ k e^{−2s} / (1 + k D (1 − e^{−2s}))`. -/
noncomputable def kStep (D s k : ℝ) : ℝ :=
  k * Real.exp (-2 * s) / (1 + k * D * (1 - Real.exp (-2 * s)))

/-- The same composition written for `k` itself, where the denominators do not vanish. -/
theorem k_step_composes (D s u k : ℝ) (h1 : 1 + k * D * (1 - Real.exp (-2 * s)) ≠ 0)
    (h2 : 1 + kStep D s k * D * (1 - Real.exp (-2 * u)) ≠ 0) :
    kStep D u (kStep D s k) = kStep D (s + u) k := by
  have e : Real.exp (-2 * (s + u)) = Real.exp (-2 * s) * Real.exp (-2 * u) := by
    rw [← Real.exp_add]
    ring_nf
  unfold kStep at h2 ⊢
  rw [e]
  generalize Real.exp (-2 * s) = a at *
  generalize Real.exp (-2 * u) = b at *
  have h3 : 1 + k * D * (1 - a * b)
      = (1 + k * D * (1 - a)) * (1 + k * a / (1 + k * D * (1 - a)) * D * (1 - b)) := by
    field_simp
    ring
  have h3' : 1 + k * D * (1 - a * b) ≠ 0 := by
    rw [h3]
    exact mul_ne_zero h1 h2
  rw [div_eq_div_iff h2 h3', h3]
  field_simp

end

end AbstractPhysics.Unification.ScaleAndRenormalization

namespace AbstractPhysics.Unification.ScaleAndRenormalization

open AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Several parameters. Write the change of the matrix `Y = K⁻¹` over an interval as
`Y ↦ N (Y + Q) Nᵀ` (`N` the inverse of the transport `M`, `Q` the accumulated noise). Two successive
changes are one change of the same form, with transport `Ms Mu` (inverse `Nu Ns`) and noise
`Qs + Ms Qu Msᵀ` (for the inverse see `transport_inverse_composes`). No commutation is used. -/
theorem matrix_parameter_composes (Ns Nu Ms Y Qs Qu : Matrix n n ℝ) (h : Ns * Ms = 1) :
    Nu * (Ns * (Y + Qs) * Nsᵀ + Qu) * Nuᵀ
      = (Nu * Ns) * (Y + (Qs + Ms * Qu * Msᵀ)) * (Nu * Ns)ᵀ := by
  have e1 : ∀ X : Matrix n n ℝ, Ns * (Ms * X) = X := fun X => by
    rw [← Matrix.mul_assoc, h, Matrix.one_mul]
  have hT : Msᵀ * Nsᵀ = 1 := by
    rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  have e2 : ∀ X : Matrix n n ℝ, Msᵀ * (Nsᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, e1, e2]
  abel

/-- A chain of two-valued variables with the weight `exp (K s s')` for neighbours: the sum over the
middle variable of three, for equal and for opposite outer values, is `(2x) · x` and `(2x) · x⁻¹` with
`x² = cosh 2K`; that is, a weight of the same form with `exp K' = x` and a factor `2x`. -/
theorem decimation_sum (K x : ℝ) (hx : 0 < x) (hx2 : x ^ 2 = Real.cosh (2 * K)) :
    Real.exp (K * 1 * 1 + K * 1 * 1) + Real.exp (K * 1 * (-1) + K * (-1) * 1) = 2 * x * x ∧
    Real.exp (K * 1 * 1 + K * 1 * (-1)) + Real.exp (K * 1 * (-1) + K * (-1) * (-1)) = 2 * x * x⁻¹ := by
  constructor
  · rw [Real.cosh_eq] at hx2
    have e1 : K * 1 * 1 + K * 1 * 1 = 2 * K := by ring
    have e2 : K * 1 * (-1) + K * (-1) * 1 = -(2 * K) := by ring
    rw [e1, e2]
    linarith
  · have e1 : K * 1 * 1 + K * 1 * (-1) = 0 := by ring
    have e2 : K * 1 * (-1) + K * (-1) * (-1) = 0 := by ring
    rw [e1, e2, Real.exp_zero]
    field_simp
    norm_num

/-- The effective parameter of that chain: with `exp (2K') = cosh 2K`, `tanh K' = tanh² K`. Here in the
form `(cosh 2K − 1) / (cosh 2K + 1) = tanh² K`. -/
theorem decimation_parameter (K : ℝ) :
    (Real.cosh (2 * K) - 1) / (Real.cosh (2 * K) + 1) = Real.tanh K ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.cosh_two_mul, div_pow, Real.cosh_sq K]
  have h1 : Real.sinh K ^ 2 + 1 ≠ 0 := by positivity
  have h2 : Real.sinh K ^ 2 + 1 + Real.sinh K ^ 2 + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- In the variable `t = tanh K` a change by the factor `a` is `t ↦ t ^ a`; a change by `a` followed by a
change by `b` is the direct change by `a b`. -/
theorem decimation_composes (t : ℝ) (a b : ℕ) : (t ^ a) ^ b = t ^ (a * b) := (pow_mul t a b).symm

/-- Where the factor is allowed to be any positive real `e^l`, the family `t ^ (e^l)` is differentiable
in `l` and its rate is `t_l log t_l`: a flow exists for this continuation and not for whole factors
alone (that whole factors give no derivative is not part of this statement). -/
theorem decimation_flow (t l : ℝ) (ht : 0 < t) :
    HasDerivAt (fun l => t ^ Real.exp l) (t ^ Real.exp l * Real.log (t ^ Real.exp l)) l := by
  have h : HasDerivAt (fun l => Real.exp (Real.log t * Real.exp l))
      (Real.exp (Real.log t * Real.exp l) * (Real.log t * Real.exp l)) l :=
    ((Real.hasDerivAt_exp l).const_mul (Real.log t)).exp
  have e : (fun l => t ^ Real.exp l) = fun l => Real.exp (Real.log t * Real.exp l) := by
    funext x
    rw [Real.rpow_def_of_pos ht]
  rw [e, Real.log_rpow ht, Real.rpow_def_of_pos ht]
  convert h using 1
  ring

/-- The change of `k` is the change of `y = 1 / k` at unit drift, inverted. -/
theorem k_step_is_inverse_form (D s k : ℝ) (hk : k ≠ 0) (h : 1 + k * D * (1 - Real.exp (-2 * s)) ≠ 0) :
    (parameterStep 1 D s k⁻¹)⁻¹ = kStep D s k := by
  unfold parameterStep kStep
  have e : Real.exp (2 * 1 * s) = (Real.exp (-2 * s))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  rw [e]
  have ha := Real.exp_pos (-2 * s)
  generalize Real.exp (-2 * s) = a at *
  have e2 : a⁻¹ * k⁻¹ + D / 1 * (a⁻¹ - 1) = (1 + k * D * (1 - a)) / (k * a) := by
    field_simp
  rw [e2, inv_div]

/-- On the domain of the model (`y > 0`, `D ≥ 0`, an interval `s ≥ 0`, a drift of either sign) the
parameter stays positive. -/
theorem parameter_step_pos (c D s y : ℝ) (hc : c ≠ 0) (hD : 0 ≤ D) (hs : 0 ≤ s) (hy : 0 < y) :
    0 < parameterStep c D s y := by
  unfold parameterStep
  have h1 : 0 < Real.exp (2 * c * s) * y := mul_pos (Real.exp_pos _) hy
  have h2 : 0 ≤ D / c * (Real.exp (2 * c * s) - 1) := by
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · have : Real.exp (2 * c * s) ≤ 1 := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonneg_of_nonpos hD hneg.le) (by linarith)
    · have : 1 ≤ Real.exp (2 * c * s) := by
        rw [← Real.exp_zero]
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact mul_nonneg (div_nonneg hD hpos.le) (by linarith)
  linarith

/-- On the domain `k ≥ 0`, `D ≥ 0`, `s ≥ 0` the denominator of the change of `k` is positive. -/
theorem k_step_denominator_pos (D s k : ℝ) (hD : 0 ≤ D) (hs : 0 ≤ s) (hk : 0 ≤ k) :
    0 < 1 + k * D * (1 - Real.exp (-2 * s)) := by
  have : Real.exp (-2 * s) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have h : 0 ≤ k * D * (1 - Real.exp (-2 * s)) := mul_nonneg (mul_nonneg hk hD) (by linarith)
  linarith

/-- And the changed parameter is again in the domain. -/
theorem k_step_nonneg (D s k : ℝ) (hD : 0 ≤ D) (hs : 0 ≤ s) (hk : 0 ≤ k) : 0 ≤ kStep D s k := by
  unfold kStep
  exact div_nonneg (mul_nonneg hk (Real.exp_pos _).le) (k_step_denominator_pos D s k hD hs hk).le

/-- So on the domain the composition holds with no further hypothesis. -/
theorem k_step_composes_on_domain (D s u k : ℝ) (hD : 0 ≤ D) (hs : 0 ≤ s) (hu : 0 ≤ u) (hk : 0 ≤ k) :
    kStep D u (kStep D s k) = kStep D (s + u) k :=
  k_step_composes D s u k (k_step_denominator_pos D s k hD hs hk).ne'
    (k_step_denominator_pos D u _ hD hu (k_step_nonneg D s k hD hs hk)).ne'

/-- Over a backward interval the algebraic map can leave the domain: unit drift and diffusion, the
interval `−(log 2)/2`, from `y = 1/4`, give a negative value. Backward intervals are not aggregations. -/
theorem parameter_step_leaves_domain :
    parameterStep 1 1 (-(Real.log 2) / 2) (1 / 4) < 0 := by
  unfold parameterStep
  have e : 2 * 1 * (-(Real.log 2) / 2) = -Real.log 2 := by ring
  rw [e, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The inverse transports compose in the order used in `matrix_parameter_composes`: `Nu Ns` is the
inverse of `Ms Mu`. -/
theorem transport_inverse_composes (Ns Nu Ms Mu : Matrix n n ℝ) (hs : Ns * Ms = 1) (hu : Nu * Mu = 1) :
    (Nu * Ns) * (Ms * Mu) = 1 := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ns, hs, Matrix.one_mul, hu]

/-- With `exp (2K') = cosh 2K`, the effective coupling satisfies `tanh K' = tanh² K`. -/
theorem decimation_tanh (K K' : ℝ) (h : Real.exp (2 * K') = Real.cosh (2 * K)) :
    Real.tanh K' = Real.tanh K ^ 2 := by
  rw [← decimation_parameter, ← h, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have e2 : Real.exp (2 * K') = Real.exp K' * Real.exp K' := by
    rw [← Real.exp_add]
    ring_nf
  have hpos := Real.exp_pos K'
  rw [e2, Real.exp_neg]
  field_simp

/-- The matrix of weights of the chain, `exp (K s s')`, and its powers: keeping every `(b+1)`-th variable
gives the matrix with entries `((2 cosh K)^(b+1) ± (2 sinh K)^(b+1)) / 2`. -/
theorem chain_power (K : ℝ) (b : ℕ) :
    (!![Real.exp K, Real.exp (-K); Real.exp (-K), Real.exp K] : Matrix (Fin 2) (Fin 2) ℝ) ^ (b + 1)
      = !![((2 * Real.cosh K) ^ (b + 1) + (2 * Real.sinh K) ^ (b + 1)) / 2,
           ((2 * Real.cosh K) ^ (b + 1) - (2 * Real.sinh K) ^ (b + 1)) / 2;
           ((2 * Real.cosh K) ^ (b + 1) - (2 * Real.sinh K) ^ (b + 1)) / 2,
           ((2 * Real.cosh K) ^ (b + 1) + (2 * Real.sinh K) ^ (b + 1)) / 2] := by
  induction b with
  | zero =>
    rw [pow_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Real.cosh_eq, Real.sinh_eq] <;> ring
  | succ b ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_eq, Real.sinh_eq] <;> ring

/-- The effective parameter of the `(b+1)`-fold change, read from that matrix as the ratio of the
difference to the sum of its two entries, is `tanh^(b+1) K`. -/
theorem chain_power_parameter (K : ℝ) (b : ℕ) :
    (((2 * Real.cosh K) ^ (b + 1) + (2 * Real.sinh K) ^ (b + 1)) / 2
        - ((2 * Real.cosh K) ^ (b + 1) - (2 * Real.sinh K) ^ (b + 1)) / 2)
      / (((2 * Real.cosh K) ^ (b + 1) + (2 * Real.sinh K) ^ (b + 1)) / 2
        + ((2 * Real.cosh K) ^ (b + 1) - (2 * Real.sinh K) ^ (b + 1)) / 2)
      = Real.tanh K ^ (b + 1) := by
  have hc : (2 * Real.cosh K) ^ (b + 1) ≠ 0 := pow_ne_zero _ (by positivity)
  rw [Real.tanh_eq_sinh_div_cosh, div_pow]
  have hc' : Real.cosh K ^ (b + 1) ≠ 0 := pow_ne_zero _ (Real.cosh_pos K).ne'
  rw [mul_pow, mul_pow] at *
  field_simp
  ring

/-- The field model with a coupling spread over unobserved scales (the theory's item on scale; the earlier
`average_over_two_couplings`): averaging the phase over an independent spread `d₂` and then over `d₁` is the
direct average over the four couplings, with the product of the two factors. -/
theorem two_stage_coupling_average (g₀ d₁ d₂ θ : ℝ) :
    ((ph ((g₀ + d₁ + d₂) * θ) + ph ((g₀ + d₁ - d₂) * θ)) / 2
        + (ph ((g₀ - d₁ + d₂) * θ) + ph ((g₀ - d₁ - d₂) * θ)) / 2) / 2
      = (Real.cos (d₁ * θ) : ℂ) * (Real.cos (d₂ * θ) : ℂ) * ph (g₀ * θ) := by
  rw [average_over_two_couplings (g₀ + d₁) d₂ θ, average_over_two_couplings (g₀ - d₁) d₂ θ,
    ← mul_add, mul_div_assoc, average_over_two_couplings g₀ d₁ θ]
  ring

/-- The parameter does not close: where the factor has modulus below one, no single real coupling gives
the averaged phase. -/
theorem no_effective_coupling (g₀ d θ : ℝ) (h : |Real.cos (d * θ)| < 1) :
    ¬ ∃ g' : ℝ, ph (g' * θ) = (Real.cos (d * θ) : ℂ) * ph (g₀ * θ) := by
  rintro ⟨g', hg⟩
  have hn : ∀ x : ℝ, ‖ph x‖ = 1 := by
    intro x
    unfold ph
    rw [Complex.norm_exp]
    simp
  have := congrArg norm hg
  rw [norm_mul, hn, hn, mul_one, Complex.norm_real, Real.norm_eq_abs] at this
  linarith

/-- A control. The change of first order, `k ↦ (1 − 2s) k`, does not compose: two steps differ from the
direct step by `4 s u k`. -/
theorem truncated_step_defect (s u k : ℝ) :
    (1 - 2 * u) * ((1 - 2 * s) * k) - (1 - 2 * (s + u)) * k = 4 * s * u * k := by
  ring

end

end AbstractPhysics.Unification.ScaleAndRenormalization
