import Mathlib
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Mode compression

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Filter Topology InnerProductSpace ContinuousLinearMap Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem compression_iff_commutes (K : Submodule ℂ H) [K.HasOrthogonalProjection] (U : H ≃ₗᵢ[ℂ] H) :
    ((∀ ψ ∈ K, ‖K.starProjection (U ψ)‖ = ‖ψ‖) ∧ (∀ ψ ∈ K, ‖K.starProjection (U.symm ψ)‖ = ‖ψ‖))
      ↔ ∀ x, K.starProjection (U x) = U (K.starProjection x) := by
  constructor
  · rintro ⟨h1, h2⟩
    have k1 : ∀ ψ ∈ K, U ψ ∈ K := fun ψ hψ => by
      rw [Submodule.mem_iff_norm_starProjection, h1 ψ hψ, LinearIsometryEquiv.norm_map]
    have k2 : ∀ ψ ∈ K, U.symm ψ ∈ K := fun ψ hψ => by
      rw [Submodule.mem_iff_norm_starProjection, h2 ψ hψ, LinearIsometryEquiv.norm_map]
    intro x
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (k1 _ (Submodule.starProjection_apply_mem K x))
    intro w hw
    have hx : x - K.starProjection x ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
    have e : inner ℂ (U x - U (K.starProjection x)) w = inner ℂ (x - K.starProjection x) (U.symm w) := by
      rw [← map_sub, ← U.inner_map_map (x - K.starProjection x) (U.symm w), U.apply_symm_apply]
    rw [e]
    exact Submodule.inner_left_of_mem_orthogonal (k2 w hw) hx
  · intro h
    constructor
    · intro ψ hψ
      rw [h ψ, Submodule.starProjection_eq_self_iff.mpr hψ, LinearIsometryEquiv.norm_map]
    · intro ψ hψ
      have e : K.starProjection (U.symm ψ) = U.symm ψ := by
        have := h (U.symm ψ)
        rw [U.apply_symm_apply, Submodule.starProjection_eq_self_iff.mpr hψ] at this
        have t := congrArg U.symm this
        rw [U.symm_apply_apply] at t
        exact t.symm
      rw [e, LinearIsometryEquiv.norm_map]

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Filter Topology InnerProductSpace ContinuousLinearMap Finset

/-- §11.2: with `u² = (πσ²)^{-1/2} e^{-x²/σ²}`, the overlap `∫ |u(x)|² |u(x − a)|² dx`. -/
theorem gaussian_overlap (σ a : ℝ) (hσ : 0 < σ) :
    (Real.pi * σ ^ 2)⁻¹ * ∫ x : ℝ, Real.exp (-(x ^ 2 / σ ^ 2)) * Real.exp (-((x - a) ^ 2 / σ ^ 2))
      = (Real.sqrt (2 * Real.pi) * σ)⁻¹ * Real.exp (-(a ^ 2 / (2 * σ ^ 2))) := by
  have e : ∀ x : ℝ, Real.exp (-(x ^ 2 / σ ^ 2)) * Real.exp (-((x - a) ^ 2 / σ ^ 2))
      = Real.exp (-(a ^ 2 / (2 * σ ^ 2))) * Real.exp (-(2 / σ ^ 2) * (x - a / 2) ^ 2) := by
    intro x
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(2 / σ ^ 2) * y ^ 2)) (a / 2),
    integral_gaussian]
  have hA : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hs : Real.sqrt (Real.pi / (2 / σ ^ 2)) = Real.pi * σ / Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    have hA' : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
      Real.mul_self_sqrt (by positivity)
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    rw [div_mul_div_comm, hA']
    field_simp
  rw [hs]
  field_simp

theorem overlap_ratio (σ a : ℝ) (hσ : 0 < σ) :
    ((Real.pi * σ ^ 2)⁻¹ * ∫ x : ℝ, Real.exp (-(x ^ 2 / σ ^ 2)) * Real.exp (-((x - a) ^ 2 / σ ^ 2)))
      / ((Real.pi * σ ^ 2)⁻¹ * ∫ x : ℝ, Real.exp (-(x ^ 2 / σ ^ 2)) * Real.exp (-((x - 0) ^ 2 / σ ^ 2)))
      = Real.exp (-(a ^ 2 / (2 * σ ^ 2))) := by
  rw [gaussian_overlap σ a hσ, gaussian_overlap σ 0 hσ]
  have : Real.sqrt (2 * Real.pi) * σ ≠ 0 := by positivity
  simp
  field_simp

/-- `∫ x² e^{-2x²} dx = ¼ ∫ e^{-2x²} dx`. -/
theorem second_moment_gaussian :
    ∫ x : ℝ, x ^ 2 * Real.exp (-2 * x ^ 2) = (1 / 4) * ∫ x : ℝ, Real.exp (-2 * x ^ 2) := by
  have h1 := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := 2) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x ^ (2 : ℝ) * Real.exp (-2 * x ^ (2 : ℝ))
      = ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-2 * x ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi (fun x _ => by simp only [Real.rpow_two])
  have h3 := integral_comp_abs (f := fun x : ℝ => x ^ 2 * Real.exp (-2 * x ^ 2))
  simp only [sq_abs] at h3
  have hG : Real.Gamma ((2 + 1) / 2) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hp : (2 : ℝ) ^ (-(2 + 1) / 2 : ℝ) = (Real.sqrt 2)⁻¹ / 2 := by
    rw [show (-(2 + 1) / 2 : ℝ) = -(1 / 2) + -1 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, Real.rpow_neg_one]
    ring
  rw [h3, ← h2, h1, hG, hp, integral_gaussian, Real.sqrt_div (by positivity)]
  have h2' : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  ring

/-- §11.4: with `u₀⁴ = π⁻¹ e^{-2x²}` and `u₀² u₁² = 2x² · π⁻¹ e^{-2x²}` (for `u₁ = √2 x u₀`), the entry
from `00` to `11` is half the overlap at distance nought. -/
theorem offdiagonal_half_overlap :
    ∫ x : ℝ, 2 * x ^ 2 * (Real.pi⁻¹ * Real.exp (-2 * x ^ 2))
      = (1 / 2) * ∫ x : ℝ, Real.pi⁻¹ * Real.exp (-2 * x ^ 2) := by
  have e : ∀ x : ℝ, 2 * x ^ 2 * (Real.pi⁻¹ * Real.exp (-2 * x ^ 2))
      = (2 * Real.pi⁻¹) * (x ^ 2 * Real.exp (-2 * x ^ 2)) := by intro x; ring
  simp_rw [e]
  rw [integral_const_mul, integral_const_mul, second_moment_gaussian]
  ring

/-- §11.4: the matrix of the four-dimensional compression for one particle of each species in the
modes `u₀, u₁`, in the order `00, 01, 10, 11`, with `g` the overlap at distance nought: the kinetic
part `diag(1, 2, 2, 3)` and the contact entries `g, g/2, 3g/4` (the others vanish by parity). -/
noncomputable def compM (g : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 + g, 0, 0, g / 2; 0, 2 + g / 2, g / 2, 0; 0, g / 2, 2 + g / 2, 0; g / 2, 0, 0, 3 + 3 * g / 4]

theorem compression_matrix (g : ℝ) :
    (compM g).IsSymm ∧ compM g 0 0 - 1 = g ∧ compM g 0 3 = g / 2
      ∧ (compM g * compM g) 0 0 = (1 + g) ^ 2 + (g / 2) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold compM; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.transpose_apply]
  · simp [compM]
  · simp [compM]
  · simp [compM, Matrix.mul_apply, Fin.sum_univ_four]; ring

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Filter Topology

/-- §11.1: a function that vanishes off one sphere of wave vectors vanishes almost everywhere. The
level sets of a dispersion that is strictly increasing in the modulus (as `ε + κ |k|^{2s}`) are such
spheres. -/
theorem no_invariant_single_mode (d : ℕ) (f : EuclideanSpace ℝ (Fin (d+1)) → ℂ) (r : ℝ)
    (h : ∀ᵐ k, ‖k‖ ≠ r → f k = 0) : f =ᵐ[volume] 0 := by
  have hn : (volume : Measure (EuclideanSpace ℝ (Fin (d+1)))) (Metric.sphere 0 r) = 0 :=
    Measure.addHaar_sphere _ _ _
  have : ∀ᵐ k : EuclideanSpace ℝ (Fin (d+1)), k ∉ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) r :=
    measure_eq_zero_iff_ae_notMem.mp hn
  filter_upwards [h, this] with k h1 h2
  exact h1 (by simpa using h2)

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Finset

open scoped ENNReal

/-- 11.14: a decimal value -/
theorem overlap_decimal_value : |1 / Real.sqrt (2 * Real.pi) - 0.3989422804| < 1e-10 := by
  have a := Real.pi_gt_d20
  have b := Real.pi_lt_d20
  have l : (2.50662827463:ℝ) < Real.sqrt (2*Real.pi) := Real.lt_sqrt_of_sq_lt (by nlinarith)
  have u : Real.sqrt (2*Real.pi) < 2.50662827464 := (Real.sqrt_lt' (by norm_num)).2 (by nlinarith)
  have p : 0 < Real.sqrt (2*Real.pi) := by linarith
  rw [abs_lt]; constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ p]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ p]; nlinarith

/-- 11.4: a mode kept up to a factor by free motion at all times lies on one level set of the dispersion -/
theorem invariant_mode_on_level_set {E : Type*} [MeasurableSpace E] (μ : Measure E) (ω : E → ℝ) (f : E → ℂ)
    (h : ∀ t : ℝ, ∃ l : ℂ, ∀ᵐ k ∂μ, Complex.exp (t * ω k * Complex.I) * f k = l * f k) :
    ∃ r : ℝ, ∀ᵐ k ∂μ, ω k ≠ r → f k = 0 := by
  choose l hl using h
  have all : ∀ᵐ k ∂μ, ∀ q : ℚ, Complex.exp (((q:ℝ):ℂ) * ω k * Complex.I) * f k = l q * f k :=
    ae_all_iff.2 fun q => hl q
  by_cases hz : ∀ᵐ k ∂μ, f k = 0
  · exact ⟨0, hz.mono fun k hk _ => hk⟩
  · have hf : ∃ᵐ k ∂μ, f k ≠ 0 := Filter.not_eventually.mp hz
    obtain ⟨k₀, h0, hk0⟩ := (hf.and_eventually all).exists
    refine ⟨ω k₀, all.mono fun k hk hne => ?_⟩
    by_contra hfk
    have eq : ∀ q : ℚ, Complex.exp (((q:ℝ):ℂ) * ω k * Complex.I) = Complex.exp (((q:ℝ):ℂ) * ω k₀ * Complex.I) :=
      fun q => (mul_right_cancel₀ hfk (hk q)).trans (mul_right_cancel₀ h0 (hk0 q)).symm
    have eqr : (fun t : ℝ => Complex.exp ((t:ℂ) * ω k * Complex.I)) = fun t : ℝ => Complex.exp ((t:ℂ) * ω k₀ * Complex.I) :=
      Continuous.ext_on Rat.denseRange_cast (by fun_prop) (by fun_prop) (by rintro _ ⟨q, rfl⟩; exact eq q)
    have d (w : ℝ) : HasDerivAt (fun t : ℝ => Complex.exp ((t:ℂ) * w * Complex.I)) (w * Complex.I) 0 := by
      have := (((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const (w:ℂ)).mul_const Complex.I).cexp
      simpa using this
    have := (d (ω k)).unique (eqr ▸ d (ω k₀))
    exact hne (by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero this)

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
