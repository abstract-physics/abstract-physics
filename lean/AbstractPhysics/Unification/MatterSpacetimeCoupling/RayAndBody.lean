import Mathlib

/-!
# Ray and body

Node of the theory: `Unification.MatterSpacetimeCoupling`.
-/

namespace AbstractPhysics.Unification.MatterSpacetimeCoupling

section

open Finset

/-- One pair (factor of cycles `exp(-κσ/c²)`, factor of lengths `exp((λ-κ/c²)σ)`) gives the ray index
`exp(λσ)` and the slow-body rate `κ` for every `λ`, `κ`: no relation between them is needed. -/
theorem one_pair_reads_both (lam κ c σ : ℝ) (hc : c ≠ 0) :
    Real.exp ((lam - κ / c ^ 2) * σ) / Real.exp (-(κ / c ^ 2) * σ) = Real.exp (lam * σ)
    ∧ HasDerivAt (fun s => -c ^ 2 * Real.log (Real.exp (-(κ / c ^ 2) * s))) κ σ := by
  constructor
  · rw [← Real.exp_sub]; congr 1; ring
  · have e : (fun s => -c ^ 2 * Real.log (Real.exp (-(κ / c ^ 2) * s))) = fun s => κ * s := by
      funext s; rw [Real.log_exp]; field_simp
    rw [e]; simpa using (hasDerivAt_id σ).const_mul κ

end

end AbstractPhysics.Unification.MatterSpacetimeCoupling

namespace AbstractPhysics.Unification.MatterSpacetimeCoupling

section

open Finset

/-- A ray is turned by `lam · D` and a slow body by `g m / (mi v²) · D`, with `D` the same integral of
the transverse gradient of the scalar: the ratio is `lam mi v² / (g m)`, and the two agree exactly when
`lam mi v² = g m`. -/
theorem deflection_ratio (lam g m mi v D : ℝ) (hg : g ≠ 0) (hm : m ≠ 0) (hmi : mi ≠ 0) (hv : v ≠ 0) (hD : D ≠ 0) :
    lam * D / (g * m / (mi * v ^ 2) * D) = lam * mi * v ^ 2 / (g * m)
    ∧ (lam * D = g * m / (mi * v ^ 2) * D ↔ lam * mi * v ^ 2 = g * m) := by
  constructor
  · field_simp
  · constructor
    · intro h
      have := mul_right_cancel₀ hD h
      field_simp at this
      linarith
    · intro h
      have : lam = g * m / (mi * v ^ 2) := by field_simp; linarith
      rw [this]

end

end AbstractPhysics.Unification.MatterSpacetimeCoupling
