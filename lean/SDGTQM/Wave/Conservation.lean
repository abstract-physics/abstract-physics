import SDGTQM.Wave.Functional

/-!
# SDGT-QM: local conservation of the squared amplitude (QM (23)–(24))

Input: the Euler–Lagrange equations QM (14) (`elU = 0`, `elV = 0`), `a ≠ 0`.
With `n = u² + v²` and `j = (2b/a) Im(ψ* ∇ψ) = (2b/a)(u ∇v − v ∇u)`:
`∂ₜn + ∇·j = 0`, for values at a point. The real potential cancels.
-/

open Matrix

namespace SDGTQM

/-- `∇·(u ∇v − v ∇u) = u ∇²v − v ∇²u` (the gradient terms cancel). -/
theorem flux_divergence (u v lu lv : ℝ) (gu gv : Fin 3 → ℝ) :
    (gu ⬝ᵥ gv + u * lv) - (gv ⬝ᵥ gu + v * lu) = u * lv - v * lu := by
  simp [dotProduct, Fin.sum_univ_three]; ring

/-- **QM (24):** `∂ₜn + ∇·j = 0` on solutions. -/
theorem amplitude_conservation (a b V u v ut vt lu lv : ℝ) (ha : a ≠ 0)
    (hU : elU a b V u vt lu = 0) (hV : elV a b V v ut lv = 0) :
    2 * (u * ut + v * vt) + 2 * b / a * (u * lv - v * lu) = 0 := by
  simp only [elU, elV] at hU hV
  field_simp
  linear_combination u * hV - v * hU

/-- QM (24): the coefficient of the flux is `a/m` for `m = a²/(2b)`. -/
theorem flux_coefficient (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    2 * b / a = a / (a ^ 2 / (2 * b)) := by
  field_simp

end SDGTQM
