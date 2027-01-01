import Mathlib.Tactic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# SDGT-QM: the wave functional and its Euler–Lagrange equations (QM (6)–(14))

Equation numbers marked QM are those of the statement of that branch of the theory.
Input: the single added functional QM (8), in its two-real-component form QM (7):

  `L = a (v ∂ₜu − u ∂ₜv) − b (|∇u|² + |∇v|²) − V (u² + v²)`.

Statements here are for **values at a point**: `u, v` and the values of their derivatives
(`ut, vt`, gradients `gu, gv`, Laplacians `lu, lv`) are independent real quantities. The passage
to fields over space and time (integration, boundary terms) is by hand.

* QM (8) = QM (7): the complex form of the time term.
* The exact expansion of the density to second order in a variation.
* QM (11)–(12): the first variation is the Euler–Lagrange part plus a time derivative and a
  divergence (the terms discarded "with endpoint variations zero").
* QM (12) ⇔ QM (14): the complex equation `i a ∂ₜψ = −b ∇²ψ + V ψ` and the two real equations.
* QM (13): `m = a²/(2b)`.
-/

open Matrix

namespace SDGTQM

/-- QM (7): the density of the wave functional in two real components. -/
def waveDensity (a b V u v ut vt : ℝ) (gu gv : Fin 3 → ℝ) : ℝ :=
  a * (v * ut - u * vt) - b * (gu ⬝ᵥ gu + gv ⬝ᵥ gv) - V * (u ^ 2 + v ^ 2)

/-- **QM (8) = QM (7):** with `ψ = u + i v`,
`(i a/2)(ψ* ∂ₜψ − ψ ∂ₜψ*) = a (v ∂ₜu − u ∂ₜv)`. -/
theorem complex_time_term (a u v ut vt : ℝ) :
    (Complex.I * a / 2) * ((starRingEnd ℂ) (u + v * Complex.I) * (ut + vt * Complex.I)
        - (u + v * Complex.I) * (starRingEnd ℂ) (ut + vt * Complex.I))
      = ((a * (v * ut - u * vt) : ℝ) : ℂ) := by
  apply Complex.ext <;> simp <;> ring

/-- `|ψ|² = u² + v²`: the last term of QM (8) is that of QM (7) (and likewise, component by
component, for `|∇ψ|²`). -/
theorem complex_modulus (u v : ℝ) :
    (starRingEnd ℂ) (u + v * Complex.I) * (u + v * Complex.I) = ((u ^ 2 + v ^ 2 : ℝ) : ℂ) := by
  have h : (starRingEnd ℂ) (u + v * Complex.I) = u - v * Complex.I := by
    apply Complex.ext <;> simp
  rw [h]; push_cast; linear_combination (-(v : ℂ) ^ 2) * Complex.I_sq

/-- **The first variation of the density** (the coefficient of `ε`) and the second-order term:
the density is quadratic, so the expansion is exact. -/
theorem waveDensity_expansion (a b V ε u v ut vt δu δv δut δvt : ℝ)
    (gu gv δgu δgv : Fin 3 → ℝ) :
    waveDensity a b V (u + ε * δu) (v + ε * δv) (ut + ε * δut) (vt + ε * δvt)
        (gu + ε • δgu) (gv + ε • δgv)
      = waveDensity a b V u v ut vt gu gv
        + ε * (a * (δv * ut + v * δut - δu * vt - u * δvt)
              - 2 * b * (gu ⬝ᵥ δgu + gv ⬝ᵥ δgv) - 2 * V * (u * δu + v * δv))
        + ε ^ 2 * waveDensity a b V δu δv δut δvt δgu δgv := by
  simp [waveDensity, dotProduct, Fin.sum_univ_three]; ring

/-- The Euler–Lagrange expression for the variation of `u` (QM (14), second equation, times 2). -/
def elU (a b V u vt lu : ℝ) : ℝ := -(2 * a * vt) + 2 * b * lu - 2 * V * u

/-- The Euler–Lagrange expression for the variation of `v` (QM (14), first equation, times 2). -/
def elV (a b V v ut lv : ℝ) : ℝ := 2 * a * ut + 2 * b * lv - 2 * V * v

/-- **QM (11)–(12), with the discarded terms written out.** The first variation equals
`elU δu + elV δv + ∂ₜ[a (v δu − u δv)] − ∇·[2b (δu ∇u + δv ∇v)]`, the last two expanded by
the product rule in the values of the derivatives. -/
theorem firstVariation_divergence_form (a b V u v ut vt lu lv δu δv δut δvt : ℝ)
    (gu gv δgu δgv : Fin 3 → ℝ) :
    a * (δv * ut + v * δut - δu * vt - u * δvt)
        - 2 * b * (gu ⬝ᵥ δgu + gv ⬝ᵥ δgv) - 2 * V * (u * δu + v * δv)
      = elU a b V u vt lu * δu + elV a b V v ut lv * δv
        + a * (vt * δu + v * δut - ut * δv - u * δvt)
        - 2 * b * ((δgu ⬝ᵥ gu + δu * lu) + (δgv ⬝ᵥ gv + δv * lv)) := by
  simp [elU, elV, dotProduct, Fin.sum_univ_three]; ring

/-- **QM (12) ⇔ QM (14):** the two real Euler–Lagrange equations are the real and imaginary
parts of `i a ∂ₜψ = −b ∇²ψ + V ψ`. -/
theorem schrodinger_iff (a b V u v ut vt lu lv : ℝ) :
    (elU a b V u vt lu = 0 ∧ elV a b V v ut lv = 0)
      ↔ Complex.I * a * (ut + vt * Complex.I)
          = -(b : ℂ) * (lu + lv * Complex.I) + V * (u + v * Complex.I) := by
  simp only [elU, elV, Complex.ext_iff]
  simp
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- **QM (13):** with `m = a²/(2b)`, the coefficient `b` is `a²/(2m)`. -/
theorem mass_coefficient (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    b = a ^ 2 / (2 * (a ^ 2 / (2 * b))) := by
  field_simp

end SDGTQM
