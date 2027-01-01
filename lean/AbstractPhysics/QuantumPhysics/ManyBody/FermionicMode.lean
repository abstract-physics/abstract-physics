import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fermionic mode

Node of the theory: `QuantumPhysics.ManyBody`.
-/

namespace AbstractPhysics.QuantumPhysics.ManyBody

section

open Finset

variable {ι : Type*}

/-- Branch T8: one fermionic mode. With `c = !![0, 1; 0, 0]` and `c† = !![0, 0; 1, 0]`:
`c c† + c† c = 1`, `c c = 0`, `c† c† = 0`. -/
theorem fermionic_mode_anticommutators :
    (!![0, 1; 0, 0] * !![0, 0; 1, 0] + !![0, 0; 1, 0] * !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1
    ∧ (!![0, 1; 0, 0] * !![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 0
    ∧ (!![0, 0; 1, 0] * !![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

end

end AbstractPhysics.QuantumPhysics.ManyBody

namespace AbstractPhysics.QuantumPhysics.ManyBody

section

open Finset

/-- Lowering of the first and of the second mode on the basis `00, 01, 10, 11`, the second with the
sign `(−1)^{n₁}`. -/
def fb₁ : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]

def fb₂ : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 0, 0]

theorem car_two_modes :
    fb₁ * fb₁.transpose + fb₁.transpose * fb₁ = 1 ∧ fb₂ * fb₂.transpose + fb₂.transpose * fb₂ = 1
    ∧ fb₁ * fb₂ + fb₂ * fb₁ = 0 ∧ fb₁ * fb₂.transpose + fb₂.transpose * fb₁ = 0
    ∧ fb₁ * fb₁ = 0 ∧ fb₂ * fb₂ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end

end AbstractPhysics.QuantumPhysics.ManyBody
