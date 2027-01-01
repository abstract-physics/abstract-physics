import Mathlib
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ModeCompression

/-!
# Signals

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Filter Topology

/-- §11.2: for a finite measure with finite first moment the matrix element `∫ e^{-itE/ħ} dμ` is
differentiable at nought, with derivative `−(i/ħ) ∫ E dμ`. -/
theorem slope_at_nought (μ : Measure ℝ) [IsFiniteMeasure μ] (h : Integrable (fun E : ℝ => E) μ) (ħ : ℝ) :
    HasDerivAt (fun t : ℝ => ∫ E, Complex.exp (-(Complex.I * (t * E / ħ : ℝ))) ∂μ)
      (∫ E, -(Complex.I * ((E / ħ : ℝ) : ℂ)) ∂μ) 0 := by
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ)
    (F := fun (t : ℝ) (E : ℝ) => Complex.exp (-(Complex.I * (t * E / ħ : ℝ))))
    (F' := fun (t : ℝ) (E : ℝ) => Complex.exp (-(Complex.I * (t * E / ħ : ℝ))) * -(Complex.I * ((E / ħ : ℝ) : ℂ)))
    (x₀ := 0) (s := Set.univ) (bound := fun E => |E / ħ|) univ_mem
    (Eventually.of_forall fun t => by fun_prop) ?_ (by fun_prop) ?_ ?_ ?_
  · simpa using key.2
  · simp
  · refine Eventually.of_forall fun E t _ => ?_
    have : ‖Complex.exp (-(Complex.I * (t * E / ħ : ℝ)))‖ = 1 := by
      rw [show -(Complex.I * ((t * E / ħ : ℝ) : ℂ)) = ((-(t * E / ħ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, this]; simp [abs_div]
  · exact (h.div_const ħ).abs
  · refine Eventually.of_forall fun E t _ => ?_
    have h1 : HasDerivAt (fun t : ℝ => ((t * E / ħ : ℝ) : ℂ)) ((E / ħ : ℝ) : ℂ) t := by
      have : HasDerivAt (fun t : ℝ => t * E / ħ) (E / ħ) t := by
        simpa using ((hasDerivAt_id t).mul_const E).div_const ħ
      exact this.ofReal_comp
    exact ((h1.const_mul Complex.I).neg).cexp

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset

theorem signal_at_small_times (D : ℝ → ℂ) (D' : ℂ) (h : HasDerivAt D D' 0) (hne : D' ≠ 0) :
    ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, D t ≠ D 0 :=
  h.eventually_ne hne

theorem slope_with_collective_term (DL : ℝ → ℂ) (d κ : ℂ) (hDL : HasDerivAt DL d 0) (h0 : DL 0 = 1) :
    HasDerivAt (fun t : ℝ => Complex.exp (κ * t) * DL t) (κ + d) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp (κ * t)) (Complex.exp (κ * (0 : ℝ)) * κ) 0 := by
    have : HasDerivAt (fun t : ℝ => κ * (t : ℂ)) κ 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul κ
    exact this.cexp
  have h := h1.mul hDL
  convert h using 1
  simp [h0]

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset

/-- row 11.17 at every distance -/
theorem slope_every_distance (DL C : ℝ → ℂ) (e γ w0 σ a : ℝ) (hσ : 0 < σ) (h0 : DL 0 = 1)
    (hD : HasDerivAt DL (-(Complex.I * ((e + w0 * ((Real.pi * σ ^ 2)⁻¹ * ∫ x : ℝ, Real.exp (-(x ^ 2 / σ ^ 2)) * Real.exp (-((x - a) ^ 2 / σ ^ 2))) : ℝ) : ℂ))) 0)
    (hC : HasDerivAt C (-(Complex.I * (e : ℂ))) 0) :
    ∃ D' : ℂ, HasDerivAt (fun t : ℝ => Complex.exp (-(Complex.I * γ) * t) * DL t - C t) D' 0
      ∧ Complex.I * D' = ((γ + w0 / (Real.sqrt (2 * Real.pi) * σ) * Real.exp (-(a ^ 2 / (2 * σ ^ 2))) : ℝ) : ℂ) := by
  refine ⟨_, (slope_with_collective_term DL _ _ hD h0).sub hC, ?_⟩
  rw [gaussian_overlap σ a hσ]
  push_cast
  ring_nf
  rw [Complex.I_sq]; ring

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
