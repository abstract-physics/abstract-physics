import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CrossProduct

/-!
# waves with sources

The field equations of EM (7)–(8) with sources, `J = C + ∇×M`:

  `∇·(ρ_s X) = −γρ`,   `∂ₜ(ρ_s X) + ∇×(H Y) = γ J`,   `X = ∂ₜa + ∇ψ`, `Y = ∇×a`.

* On a mode (symbols `s`, `k`; linear statements): under the representation condition
  `ρ_s s ψ + H k·a = 0` the left sides are `(ρ_s s² − H k·k) a` and, multiplied by `H`,
  `−ρ_s (ρ_s s² − H k·k) ψ`: each potential obeys the wave operator with its own source.
* The profile `F(t − r/c)`: its derivatives in `t` and in `r`; `g_tt = c² g_rr`. With
  `∇²(g/r) = g_rr/r` for a radial function (by hand), `F(t − r/c)/r` solves the wave equation
  away from the origin.
* Far field of a time-dependent moment `m(t)` at the origin,
  `a = G [ṁ(t_r) × n/(c r) + m(t_r) × n/r²]`, `G = γ/(4πH)`: with `w = m̈ × n`, `n·n = 1`, the
  flux `−H X × Y` is along `n` with magnitude `H G² |w|²/(c³ r²)`, and
  `|w|² = |m̈|² − (m̈·n)²`. With the angular integral `8π/3` (by hand; checked numerically)
  the power is `γ² |m̈|²/(6π H c³) = κ |m̈|²/(6π c³)`.
-/

open Matrix

namespace SDGTEM

/-- The second field equation on a mode under the condition `ρ_s s ψ + H k·a = 0`. -/
theorem sourced_vector_equation {K : Type*} [CommRing K] (ρ H s ψ : K) (k a : Fin 3 → K)
    (hc : ρ * s * ψ + H * (k ⬝ᵥ a) = 0) :
    s • (ρ • (s • a + ψ • k)) + k ⨯₃ (H • (k ⨯₃ a)) = (ρ * s ^ 2 - H * (k ⬝ᵥ k)) • a := by
  have hc' : ρ * s * ψ + H * (k 0 * a 0 + k 1 * a 1 + k 2 * a 2) = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hc
  ext j
  fin_cases j <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]
  · linear_combination (k 0) * hc'
  · linear_combination (k 1) * hc'
  · linear_combination (k 2) * hc'

/-- The first field equation on a mode under the same condition, multiplied by `H`. -/
theorem sourced_scalar_equation {K : Type*} [CommRing K] (ρ H s ψ : K) (k a : Fin 3 → K)
    (hc : ρ * s * ψ + H * (k ⬝ᵥ a) = 0) :
    H * (k ⬝ᵥ (ρ • (s • a + ψ • k))) = -(ρ * (ρ * s ^ 2 - H * (k ⬝ᵥ k)) * ψ) := by
  simp only [dotProduct_smul, dotProduct_add, smul_eq_mul]
  linear_combination (ρ * s) * hc

/-- The retarded profile: derivative in `t`. -/
theorem retarded_profile_time (F : ℝ → ℝ) (F' r c t : ℝ) (hF : HasDerivAt F F' (t - r / c)) :
    HasDerivAt (fun τ => F (τ - r / c)) F' t := by
  have h : HasDerivAt (fun τ : ℝ => τ - r / c) 1 t := (hasDerivAt_id t).sub_const _
  have h2 := hF.comp t h
  rw [mul_one] at h2
  exact h2

/-- The retarded profile: derivative in `r`. -/
theorem retarded_profile_radius (F : ℝ → ℝ) (F' r c t : ℝ) (hF : HasDerivAt F F' (t - r / c)) :
    HasDerivAt (fun x => F (t - x / c)) (-(F' / c)) r := by
  have h : HasDerivAt (fun x : ℝ => t - x / c) (-(1 / c)) r :=
    ((hasDerivAt_id r).div_const c).const_sub t
  have h2 := hF.comp r h
  have e : F' * -(1 / c) = -(F' / c) := by ring
  rw [e] at h2
  exact h2

/-- **The spherical wave:** for `g(r,t) = F(t − r/c)`, with `F' = F1`, `F1' = F2`
(the first derivatives are `retarded_profile_time`, `retarded_profile_radius`): the second derivative
in `t` is `F2`, in `r` it is `F2/c²`, so `g_tt − c² g_rr = 0`. -/
theorem retarded_profile_wave (F1 : ℝ → ℝ) (F2 r c t : ℝ) (hc : c ≠ 0)
    (hF1 : HasDerivAt F1 F2 (t - r / c)) :
    HasDerivAt (fun τ => F1 (τ - r / c)) F2 t
      ∧ HasDerivAt (fun x => -(F1 (t - x / c) / c)) (F2 / c ^ 2) r
      ∧ F2 - c ^ 2 * (F2 / c ^ 2) = 0 := by
  refine ⟨retarded_profile_time F1 F2 r c t hF1, ?_, by field_simp; ring⟩
  have h := ((retarded_profile_radius F1 F2 r c t hF1).div_const c).neg
  convert h using 1; field_simp

/-- Far field: for `w·n = 0`, `n·n = 1`: `w × (n × w) = (w·w) n`. -/
theorem far_flux_direction (w n : Fin 3 → ℝ) (hwn : w ⬝ᵥ n = 0) :
    w ⨯₃ (n ⨯₃ w) = (w ⬝ᵥ w) • n := by
  have h : w 0 * n 0 + w 1 * n 1 + w 2 * n 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hwn
  ext j
  fin_cases j <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]
  · linear_combination (-(w 0)) * h
  · linear_combination (-(w 1)) * h
  · linear_combination (-(w 2)) * h

/-- `(m × n)·n = 0`. -/
theorem cross_orthogonal (m n : Fin 3 → ℝ) : (m ⨯₃ n) ⬝ᵥ n = 0 := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- `|m × n|² = |m|² − (m·n)²` for `n·n = 1`: the angular factor `sin²θ |m|²`. -/
theorem angular_factor (m n : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    (m ⨯₃ n) ⬝ᵥ (m ⨯₃ n) = m ⬝ᵥ m - (m ⬝ᵥ n) ^ 2 := by
  have h : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hn
  simp only [cross_apply, dotProduct, Fin.sum_univ_three]
  simp
  linear_combination (m 0 * m 0 + m 1 * m 1 + m 2 * m 2) * h

/-- **The far flux of a time-dependent moment:** with `X = (G/(c r)) w`,
`Y = −(G/(c² r)) n × w`, `w = m̈ × n`: `−H X × Y = (H G² |w|²/(c³ r²)) n`. -/
theorem moment_far_flux (H G c r : ℝ) (m2 n : Fin 3 → ℝ) (hc : c ≠ 0) (hr : r ≠ 0) :
    (-H) • (((G / (c * r)) • (m2 ⨯₃ n)) ⨯₃ ((-(G / (c ^ 2 * r))) • (n ⨯₃ (m2 ⨯₃ n))))
      = (H * G ^ 2 * ((m2 ⨯₃ n) ⬝ᵥ (m2 ⨯₃ n)) / (c ^ 3 * r ^ 2)) • n := by
  have h := far_flux_direction (m2 ⨯₃ n) n (cross_orthogonal m2 n)
  have e : ((G / (c * r)) • (m2 ⨯₃ n)) ⨯₃ ((-(G / (c ^ 2 * r))) • (n ⨯₃ (m2 ⨯₃ n)))
      = (-(G / (c * r) * (G / (c ^ 2 * r)))) • ((m2 ⨯₃ n) ⨯₃ (n ⨯₃ (m2 ⨯₃ n))) := by
    ext j; fin_cases j <;> simp [cross_apply] <;> ring
  rw [e, h]
  ext j
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

/-- **The radiated power, coefficient:** `H G² (8π/3)/c³ = γ²/(6π H c³) = κ/(6π c³)` for
`G = γ/(4πH)`, `κ = γ²/H`. -/
theorem radiated_power_coefficient (H γ c : ℝ) (hH : H ≠ 0) (hc : c ≠ 0) :
    H * (γ / (4 * Real.pi * H)) ^ 2 * (8 * Real.pi / 3) / c ^ 3 = γ ^ 2 / (6 * Real.pi * H * c ^ 3)
      ∧ γ ^ 2 / (6 * Real.pi * H * c ^ 3) = (γ ^ 2 / H) / (6 * Real.pi * c ^ 3) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · field_simp; ring
  · field_simp

end SDGTEM
