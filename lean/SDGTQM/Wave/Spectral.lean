import SDGTQM.Wave.Functional

/-!
# SDGT-QM: generators and the spectral relation (QM (15)–(18))

For a mode `ψ = A exp(i(k·x − ω t))`: `∂ₜψ = −iω ψ`, `∇ψ = i k ψ`, `∇²ψ = −|k|² ψ`.

* QM (15), (16): `i a ∂ₜψ = (aω) ψ`, `−i a ∇ψ = (a k) ψ`: `E = aω`, `p = a k`.
* QM (18): the mode solves QM (12) with constant `V` exactly when `aω = b|k|² + V`; for
  `V = 0`, `E = |p|²/(2m)` with `m = a²/(2b)`.

The relation between `ω` and `k` is a derived property of a free mode of this branch; `ω` is a
mode frequency, not the characteristic frequency of the temporal law (the theory: "Their
identity cannot be assumed for arbitrary modes").
-/

open Matrix

namespace SDGTQM

/-- QM (15), (16): the generators on a mode (one component `k` of the wave vector). -/
theorem generators_on_mode (a ω k : ℝ) (A : ℂ) :
    Complex.I * a * (-Complex.I * ω * A) = ((a * ω : ℝ) : ℂ) * A
      ∧ -Complex.I * a * (Complex.I * k * A) = ((a * k : ℝ) : ℂ) * A := by
  constructor
  · push_cast; linear_combination (-(a : ℂ) * ω * A) * Complex.I_sq
  · push_cast; linear_combination (-(a : ℂ) * k * A) * Complex.I_sq

/-- **QM (18):** a mode with non-zero amplitude solves `i a ∂ₜψ = −b ∇²ψ + V ψ` if and only if
`aω = b|k|² + V`. -/
theorem mode_dispersion (a b V ω : ℝ) (kr : Fin 3 → ℝ) (A : ℂ) (hA : A ≠ 0) :
    Complex.I * a * (-Complex.I * ω * A) = -(b : ℂ) * (-((kr ⬝ᵥ kr : ℝ) : ℂ) * A) + V * A
      ↔ a * ω = b * (kr ⬝ᵥ kr) + V := by
  rw [(generators_on_mode a ω 0 A).1]
  constructor
  · intro hh
    have h1 : (((a * ω : ℝ) : ℂ) - ((b * (kr ⬝ᵥ kr) + V : ℝ) : ℂ)) * A = 0 := by
      push_cast; push_cast at hh; linear_combination hh
    rcases mul_eq_zero.mp h1 with h0 | h0
    · exact_mod_cast sub_eq_zero.mp h0
    · exact absurd h0 hA
  · intro hh; rw [hh]; push_cast; ring

/-- **QM (18):** for a free mode, `E = aω`, `p = a k`: `E = |p|²/(2m)` with `m = a²/(2b)`. -/
theorem free_energy_momentum (a b ω : ℝ) (kr : Fin 3 → ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a * ω = b * (kr ⬝ᵥ kr)) :
    a * ω = ((a • kr) ⬝ᵥ (a • kr)) / (2 * (a ^ 2 / (2 * b))) := by
  have h2 : (a • kr) ⬝ᵥ (a • kr) = a ^ 2 * (kr ⬝ᵥ kr) := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [h2, h]; field_simp

end SDGTQM
