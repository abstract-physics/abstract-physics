import Mathlib
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Readouts

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory

theorem kernel_integral {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X] (μ : Measure X)
    (u : ι → X → ℂ) (hi : ∀ j k, Integrable (fun z => (starRingEnd ℂ) (u j z) * u k z) μ)
    (hon : ∀ j k, ∫ z, (starRingEnd ℂ) (u j z) * u k z ∂μ = if j = k then 1 else 0) (x y : X) :
    ∫ z, (∑ j, u j x * (starRingEnd ℂ) (u j z)) * (∑ k, u k z * (starRingEnd ℂ) (u k y)) ∂μ
      = ∑ j, u j x * (starRingEnd ℂ) (u j y) := by
  have h1 : ∀ z, (∑ j, u j x * (starRingEnd ℂ) (u j z)) * (∑ k, u k z * (starRingEnd ℂ) (u k y))
      = ∑ j, ∑ k, (u j x * (starRingEnd ℂ) (u k y)) * ((starRingEnd ℂ) (u j z) * u k z) := by
    intro z
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => (hi j k).const_mul _))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (fun k _ => (hi j k).const_mul _)]
  simp_rw [integral_const_mul, hon]
  simp

theorem kernel_hermitian {ι X : Type*} [Fintype ι] (u : ι → X → ℂ) (x y : X) :
    (starRingEnd ℂ) (∑ j, u j y * (starRingEnd ℂ) (u j x)) = ∑ j, u j x * (starRingEnd ℂ) (u j y) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, Complex.conj_conj, mul_comm]

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset

theorem kernel_is_projection {ι X : Type*} [Fintype ι] [DecidableEq ι] (s : Finset X) (u : ι → X → ℂ)
    (hon : ∀ j k, ∑ z ∈ s, (starRingEnd ℂ) (u j z) * u k z = if j = k then 1 else 0) (x y : X) :
    ∑ z ∈ s, (∑ j, u j x * (starRingEnd ℂ) (u j z)) * (∑ k, u k z * (starRingEnd ℂ) (u k y))
      = ∑ j, u j x * (starRingEnd ℂ) (u j y) := by
  have h1 : ∀ z, (∑ j, u j x * (starRingEnd ℂ) (u j z)) * (∑ k, u k z * (starRingEnd ℂ) (u k y))
      = ∑ j, ∑ k, u j x * (starRingEnd ℂ) (u k y) * ((starRingEnd ℂ) (u j z) * u k z) := by
    intro z
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hon]
  simp

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Complex

/-- The phase `e^{−i x}` of a real number. -/
noncomputable def ph (x : ℝ) : ℂ := Complex.exp (-(Complex.I * (x : ℂ)))

theorem ph_add (x y : ℝ) : ph (x + y) = ph x * ph y := by
  unfold ph; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ph_ne_zero (x : ℝ) : ph x ≠ 0 := Complex.exp_ne_zero _

theorem ph_two_pi_int (k : ℤ) : ph (2 * Real.pi * k) = 1 := by
  unfold ph
  rw [Complex.exp_eq_one_iff]
  exact ⟨-k, by push_cast; ring⟩

theorem mixed_difference_every_sector (ε₁ ε₂ g : ℝ) (n m : ℕ) :
    (ε₁ * (n + 1) + ε₂ * (m + 1) + g * (n + 1) * (m + 1)) - (ε₁ * (n + 1) + ε₂ * m + g * (n + 1) * m)
      - (ε₁ * n + ε₂ * (m + 1) + g * n * (m + 1)) + (ε₁ * n + ε₂ * m + g * n * m) = g := by
  ring

theorem phase_ratio (ε₁ ε₂ g θ : ℝ) :
    ph (θ * (ε₁ + ε₂ + g)) / (ph (θ * ε₁) * ph (θ * ε₂)) = ph (g * θ) := by
  have h : θ * (ε₁ + ε₂ + g) = θ * ε₁ + θ * ε₂ + g * θ := by ring
  rw [h, ph_add, ph_add]
  field_simp [ph_ne_zero]

theorem average_over_two_couplings (g₀ d θ : ℝ) :
    (ph ((g₀ + d) * θ) + ph ((g₀ - d) * θ)) / 2 = (Real.cos (d * θ) : ℂ) * ph (g₀ * θ) := by
  have h1 : (g₀ + d) * θ = g₀ * θ + d * θ := by ring
  have h2 : (g₀ - d) * θ = g₀ * θ + (-(d * θ)) := by ring
  rw [h1, h2, ph_add, ph_add]
  have hc : (Real.cos (d * θ) : ℂ) = (ph (d * θ) + ph (-(d * θ))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]
    unfold ph
    push_cast
    have e1 : Complex.exp (↑d * ↑θ * Complex.I) = Complex.exp (-(Complex.I * -(↑d * ↑θ))) := by
      congr 1; ring
    have e2 : Complex.exp (-(↑d * ↑θ) * Complex.I) = Complex.exp (-(Complex.I * (↑d * ↑θ))) := by
      congr 1; ring
    rw [e1, e2]; ring
  rw [hc]; ring

theorem connected_zero_at_full_phase (ε₁ ε₂ : ℝ) (θ : ℝ) (k : ℤ) (g : ℝ) (h : g * θ = 2 * Real.pi * k) :
    ph (θ * (ε₁ + ε₂ + g)) - ph (θ * ε₁) * ph (θ * ε₂) = 0 := by
  have h' : θ * (ε₁ + ε₂ + g) = θ * ε₁ + θ * ε₂ + g * θ := by ring
  rw [h', ph_add, ph_add, h, ph_two_pi_int]; ring

/-- The two mixtures of §7: weights one half on `(0,0), (1,1)` against `(0,1), (1,0)`; the terms are
`(n + 1) e^{−iθ(ε₁ + g m)}`. -/
theorem mixtures_equal_marginals_differ (ε₁ g θ : ℝ) :
    ((1 / 2 : ℂ) * (1 * ph (θ * (ε₁ + g * 0))) + (1 / 2 : ℂ) * (2 * ph (θ * (ε₁ + g * 1))))
      - ((1 / 2 : ℂ) * (1 * ph (θ * (ε₁ + g * 1))) + (1 / 2 : ℂ) * (2 * ph (θ * (ε₁ + g * 0))))
      = ph (θ * ε₁) * (ph (g * θ) - 1) / 2 := by
  have h1 : θ * (ε₁ + g * 1) = θ * ε₁ + g * θ := by ring
  have h0 : θ * (ε₁ + g * 0) = θ * ε₁ := by ring
  rw [h1, h0, ph_add]; ring

theorem mixed_four_point (E γ θ : ℝ) : ph (θ * (E + γ)) = ph (γ * θ) * ph (θ * E) := by
  have h : θ * (E + γ) = γ * θ + θ * E := by ring
  rw [h, ph_add]

theorem one_distance_undetermined (r : ℝ) :
    ∃ L γ L' γ' : ℝ, (L, γ) ≠ (L', γ') ∧ γ + L * r = γ' + L' * r :=
  ⟨1, 0, 0, r, by simp, by ring⟩

theorem contact_strength_error (S₁ S₂ T₁ T₂ r₁ r₂ δ : ℝ) (hr : r₁ ≠ r₂)
    (h1 : |S₁ - T₁| ≤ δ) (h2 : |S₂ - T₂| ≤ δ) :
    |(S₁ - S₂) / (r₁ - r₂) - (T₁ - T₂) / (r₁ - r₂)| ≤ 2 * δ / |r₁ - r₂| := by
  have hne : r₁ - r₂ ≠ 0 := sub_ne_zero.mpr hr
  have hpos : 0 < |r₁ - r₂| := abs_pos.mpr hne
  rw [← sub_div, abs_div, div_le_div_iff_of_pos_right hpos]
  calc |S₁ - S₂ - (T₁ - T₂)| = |(S₁ - T₁) - (S₂ - T₂)| := by ring_nf
    _ ≤ |S₁ - T₁| + |S₂ - T₂| := abs_sub _ _
    _ ≤ 2 * δ := by linarith

/-- With the overlap ratio `r`: contact alone gives `r`, the collective term alone one, equal
strengths `(1 + r)/2`. -/
theorem three_ratios (r : ℝ) :
    (0 + 1 * r) / (0 + 1 * 1) = r ∧ (1 + 0 * r) / (1 + 0 * 1) = (1 : ℝ) ∧ (1 + 1 * r) / (1 + 1 * 1) = (1 + r) / 2 := by
  refine ⟨by ring, by ring, by ring⟩

theorem global_term_ratio_one (g : ℝ) (hg : g ≠ 0) : g / g = 1 := div_self hg

theorem ph_pi_int (k : ℤ) : ph (Real.pi * (2 * k)) = 1 := by
  have : Real.pi * (2 * (k : ℝ)) = 2 * Real.pi * k := by ring
  rw [this, ph_two_pi_int]

theorem ph_pi : ph Real.pi = -1 := by
  unfold ph
  rw [show -(Complex.I * (Real.pi : ℂ)) = -(↑Real.pi * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- §14: at `ε₁ = 2`, `ε₂ = 3`, `g = 1`, `θ = π`: `C₁ = 1`, `C₂ = −1`, `D = 1`, `D_c = 2`. -/
theorem check_values :
    ph (Real.pi * 2) = 1 ∧ ph (Real.pi * 3) = -1 ∧ ph (Real.pi * (2 + 3 + 1)) = 1
    ∧ ph (Real.pi * (2 + 3 + 1)) - ph (Real.pi * 2) * ph (Real.pi * 3) = 2 := by
  have h2 : ph (Real.pi * 2) = 1 := by simpa using ph_pi_int 1
  have h3 : ph (Real.pi * 3) = -1 := by
    have : Real.pi * 3 = Real.pi * 2 + Real.pi := by ring
    rw [this, ph_add, h2, ph_pi]; ring
  have h6 : ph (Real.pi * (2 + 3 + 1)) = 1 := by
    have : Real.pi * (2 + 3 + 1) = Real.pi * (2 * ((3 : ℤ) : ℝ)) := by push_cast; ring
    rw [this, ph_pi_int]
  refine ⟨h2, h3, h6, ?_⟩
  rw [h6, h2, h3]; norm_num

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
