import AbstractPhysics.AbstractStructure.Statistics.AggregatedCovariance
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import AbstractPhysics.AbstractStructure.Statistics.Covariance

/-!
# Concentration

Node of the theory: `AbstractStructure.Statistics`.
-/

namespace AbstractPhysics.AbstractStructure.Statistics.State

open AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate Finset Filter Topology

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

variable (s : State A)

/-- M4-T018. Mean square deviation from a number: `φ((X−m)*(X−m)) = Γ(X,X) + |φ(X)−m|²`. -/
theorem mean_square_deviation (X : A) (m : ℂ) :
    s.φ (star (X - m • (1 : A)) * (X - m • (1 : A)))
      = s.cov X X + conj (s.φ X - m) * (s.φ X - m) := by
  rw [cov_eq]
  simp only [star_sub, star_smul, star_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, map_sub, map_smul, s.map_star, s.map_one, smul_eq_mul]
  simp only [RCLike.star_def]
  ring

/-- M4-T018. The mean square of the centred mean is `N⁻²` times the total covariance. -/
theorem centred_mean_sq (X : ℕ → A) (N : ℕ) :
    s.φ (star (((N : ℂ)⁻¹) • ∑ i ∈ range N, s.centre (X i))
        * (((N : ℂ)⁻¹) • ∑ i ∈ range N, s.centre (X i)))
      = ((N : ℂ)⁻¹) ^ 2 * ∑ i ∈ range N, ∑ j ∈ range N, s.cov (X i) (X j) := by
  have h : s.cov (((N : ℂ)⁻¹) • ∑ i ∈ range N, X i) (((N : ℂ)⁻¹) • ∑ i ∈ range N, X i)
      = ((N : ℂ)⁻¹) ^ 2 * ∑ i ∈ range N, ∑ j ∈ range N, s.cov (X i) (X j) := by
    rw [cov_smul_left, cov_smul_right, cov_sum_sum, map_inv₀, Complex.conj_natCast]; ring
  rw [← h, cov, map_smul, map_sum]

/-- The real part of the mean square of the centred mean. -/
theorem centred_mean_sq_re (X : ℕ → A) (N : ℕ) :
    (s.φ (star (((N : ℂ)⁻¹) • ∑ i ∈ range N, s.centre (X i))
        * (((N : ℂ)⁻¹) • ∑ i ∈ range N, s.centre (X i)))).re
      = (∑ i ∈ range N, ∑ j ∈ range N, s.cov (X i) (X j)).re / (N : ℝ) ^ 2 := by
  rw [s.centred_mean_sq]
  have : ((N : ℂ)⁻¹) ^ 2 = (((N : ℝ) ^ 2)⁻¹ : ℝ) := by push_cast; ring
  rw [this, Complex.re_ofReal_mul]; ring

/-- M4-T018. The centred mean tends to zero in mean square if and only if the total covariance
is `o(N²)`. -/
theorem centred_mean_tendsto_iff (X : ℕ → A) :
    Tendsto (fun N : ℕ => (s.φ (star (((N : ℂ)⁻¹) • ∑ i ∈ range N, s.centre (X i))
        * (((N : ℂ)⁻¹) • ∑ i ∈ range N, s.centre (X i)))).re) atTop (𝓝 0)
      ↔ (fun N : ℕ => (∑ i ∈ range N, ∑ j ∈ range N, s.cov (X i) (X j)).re)
          =o[atTop] (fun N : ℕ => (N : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · exact tendsto_congr fun N => s.centred_mean_sq_re X N
  · filter_upwards [eventually_ne_atTop 0] with N hN h
    exact absurd h (by positivity)

/-- M4-T018. For identical copies the total covariance is `N² Γ(X,X)`. -/
theorem total_cov_identical (X : A) (N : ℕ) :
    ∑ _i ∈ range N, ∑ _j ∈ range N, s.cov X X = (N : ℂ) ^ 2 * s.cov X X := by
  simp only [sum_const, card_range, nsmul_eq_mul]; ring

/-- M4-T018. Hence identical copies of positive variance do not concentrate: the mean square
of the centred mean is `Γ(X,X)` for every `N ≠ 0`. -/
theorem centred_mean_sq_identical (X : A) (N : ℕ) (hN : N ≠ 0) :
    s.φ (star (((N : ℂ)⁻¹) • ∑ _i ∈ range N, s.centre X)
        * (((N : ℂ)⁻¹) • ∑ _i ∈ range N, s.centre X)) = s.cov X X := by
  rw [s.centred_mean_sq (fun _ => X) N, s.total_cov_identical]
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  field_simp

/-- M4-T018. A sequence tends to the number `m` in mean square if and only if its variance
tends to zero and its expectation tends to `m`. -/
theorem mean_tendsto_iff (Y : ℕ → A) (m : ℂ) :
    Tendsto (fun N => (s.φ (star (Y N - m • (1 : A)) * (Y N - m • (1 : A)))).re) atTop (𝓝 0)
      ↔ Tendsto (fun N => (s.cov (Y N) (Y N)).re) atTop (𝓝 0)
        ∧ Tendsto (fun N => Complex.normSq (s.φ (Y N) - m)) atTop (𝓝 0) := by
  have e : ∀ N, (s.φ (star (Y N - m • (1 : A)) * (Y N - m • (1 : A)))).re
      = (s.cov (Y N) (Y N)).re + Complex.normSq (s.φ (Y N) - m) := by
    intro N
    rw [s.mean_square_deviation, Complex.add_re]
    congr 1
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp only [e]
  constructor
  · intro h
    exact ⟨squeeze_zero (fun N => s.cov_self_nonneg _)
        (fun N => le_add_of_nonneg_right (Complex.normSq_nonneg _)) h,
      squeeze_zero (fun N => Complex.normSq_nonneg _)
        (fun N => le_add_of_nonneg_left (s.cov_self_nonneg _)) h⟩
  · rintro ⟨h1, h2⟩
    simpa using h1.add h2

end

end AbstractPhysics.AbstractStructure.Statistics.State

namespace AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate Finset Filter Topology

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

open PowerSeries

variable {F : Type*} [Field F]

/-- The derivative of a rescaled series. -/
theorem derivative_rescale (a : F) (f : F⟦X⟧) :
    PowerSeries.derivative (rescale a f) = a • rescale a (PowerSeries.derivative f) := by
  ext n
  simp only [coeff_derivative, coeff_rescale, coeff_smul, smul_eq_mul]
  ring

/-- M4-T019. Logarithmic derivative of the generating series of a mean. If `M` is the
generating series of one copy (with inverse `Mi`), the mean of `N` independent copies has
generating series `M(t/N)^N`, and its logarithmic derivative is that of `M`, rescaled:
`(M(t/N)^N)' / M(t/N)^N = (M'/M)(t/N)`. -/
theorem log_derivative_mean (M Mi : F⟦X⟧) (h : M * Mi = 1) (N : ℕ) (hN : (N : F) ≠ 0) :
    PowerSeries.derivative ((rescale ((N : F)⁻¹) M) ^ N) * (rescale ((N : F)⁻¹) Mi) ^ N
      = rescale ((N : F)⁻¹) (PowerSeries.derivative M * Mi) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at hN)
  set R := rescale ((↑(k + 1) : F)⁻¹) M with hR
  set Ri := rescale ((↑(k + 1) : F)⁻¹) Mi with hRi
  have hRR : R * Ri = 1 := by rw [hR, hRi, ← map_mul, h, map_one]
  have hpow : R ^ k * Ri ^ k = 1 := by rw [← mul_pow, hRR, one_pow]
  rw [Derivation.leibniz_pow, hR, derivative_rescale, ← hR, map_mul, ← hRi]
  simp only [Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, pow_succ]
  have hc : (algebraMap F F⟦X⟧) ((↑(k + 1) : F)⁻¹) * ((↑(k + 1) : ℕ) : F⟦X⟧) = 1 := by
    rw [← map_natCast (algebraMap F F⟦X⟧), ← map_mul, inv_mul_cancel₀ hN, map_one]
  linear_combination (rescale ((↑(k + 1) : F)⁻¹) (PowerSeries.derivative M) * Ri) *
    (hc + (algebraMap F F⟦X⟧) ((↑(k + 1) : F)⁻¹) * ((↑(k + 1) : ℕ) : F⟦X⟧) * hpow - hpow) +
    (rescale ((↑(k + 1) : F)⁻¹) (PowerSeries.derivative M) * Ri) * hpow

/-- M4-T019. Scaling of the cumulants of a mean: the `n`-th coefficient of the logarithmic
derivative of the generating series of the mean is `N⁻ⁿ` times that of one copy. The
`(n+1)`-st cumulant is `n!` times this coefficient, so that `κ_{n+1}` is divided by `Nⁿ`. -/
theorem cumulant_mean_scaling (M Mi : F⟦X⟧) (h : M * Mi = 1) (N : ℕ) (hN : (N : F) ≠ 0)
    (n : ℕ) :
    coeff n (PowerSeries.derivative ((rescale ((N : F)⁻¹) M) ^ N) * (rescale ((N : F)⁻¹) Mi) ^ N)
      = ((N : F)⁻¹) ^ n * coeff n (PowerSeries.derivative M * Mi) := by
  rw [log_derivative_mean M Mi h N hN, coeff_rescale]

end

end AbstractPhysics.AbstractStructure.Statistics
