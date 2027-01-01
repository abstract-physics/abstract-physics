import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

/-!
# Ehrenfest commutators

Node of the theory: `QuantumPhysics.QuantumMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

section

/-- **QM (32), first:** `[Ĥ, x̂_i] ψ = −(i a/m) p̂_i ψ` with `m = a²/(2b)`
(`lf` the value of `∇²ψ`, `f'` of `∂_iψ`). -/
theorem commutator_H_x (a b V x : ℝ) (f f' lf : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (-(b : ℂ) * (x * lf + 2 * f') + V * (x * f)) - x * (-(b : ℂ) * lf + V * f)
      = -(Complex.I * a / ((a ^ 2 / (2 * b) : ℝ) : ℂ)) * (-Complex.I * a * f') := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  ring_nf
  try simp only [Complex.I_sq]
  try ring

/-- **QM (32), second:** `[Ĥ, p̂_i] ψ = i a (∂_iV) ψ` (`dV` the value of `∂_iV`, `f'` of
`∂_iψ`, `lf'` of `∂_i∇²ψ = ∇²∂_iψ`). -/
theorem commutator_H_p (a b V dV : ℝ) (f f' lf' : ℂ) :
    (-(b : ℂ) * (-Complex.I * a * lf') + V * (-Complex.I * a * f'))
        - (-Complex.I * a) * (-(b : ℂ) * lf' + (dV * f + V * f'))
      = Complex.I * a * dV * f := by
  ring

/-- **QM (33):** with `d⟨A⟩/dt = (i/a)⟨[Ĥ, Â]⟩`, the two commutators give the rates
`(i/a)(−i a/m) p = p/m` and `(i/a)(i a) ∂V = −∂V`. -/
theorem ehrenfest_rates (a m : ℝ) (p dV : ℂ) (ha : a ≠ 0) (hm : m ≠ 0) :
    (Complex.I / a) * (-(Complex.I * a / m) * p) = p / m
      ∧ (Complex.I / a) * (Complex.I * a * dV) = -dV := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  constructor
  · field_simp; linear_combination (-p) * Complex.I_sq
  · field_simp; linear_combination (dV) * Complex.I_sq

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics
