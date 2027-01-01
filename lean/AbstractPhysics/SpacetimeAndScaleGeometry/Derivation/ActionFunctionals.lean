import Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Action functionals

Node of the theory: `SpacetimeAndScaleGeometry.Derivation`.
-/

namespace AbstractPhysics.SpacetimeAndScaleGeometry.Derivation

section

set_option linter.style.header false

open Matrix

/-- Equation (26) for a linear residual `R₀(G) = M G`: the exact change of `½‖R₀‖²` under
`G → G + δG` is `⟨R₀(G), M δG⟩ + ½‖M δG‖²`; the first term is the first variation. -/
theorem first_variation_of_residual {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (G δ : Fin n → ℝ) :
    (M *ᵥ (G + δ)) ⬝ᵥ (M *ᵥ (G + δ)) / 2 - (M *ᵥ G) ⬝ᵥ (M *ᵥ G) / 2
      = (M *ᵥ G) ⬝ᵥ (M *ᵥ δ) + (M *ᵥ δ) ⬝ᵥ (M *ᵥ δ) / 2 := by
  rw [mulVec_add]
  simp only [add_dotProduct, dotProduct_add]
  rw [dotProduct_comm (M *ᵥ δ) (M *ᵥ G)]
  ring

/-- For a linear residual the stationary points of `½‖R₀‖²` are exactly the solutions:
`Mᵀ M G = 0 ↔ M G = 0`. -/
theorem linear_residual_stationary_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (G : Fin n → ℝ) :
    (Mᵀ * M) *ᵥ G = 0 ↔ M *ᵥ G = 0 := by
  constructor
  · intro h
    have h2 : (M *ᵥ G) ⬝ᵥ (M *ᵥ G) = 0 := by
      have : G ⬝ᵥ ((Mᵀ * M) *ᵥ G) = 0 := by rw [h, dotProduct_zero]
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose] at this
      exact this
    exact dotProduct_self_eq_zero.mp h2
  · intro h
    rw [← mulVec_mulVec, h, mulVec_zero]

/-- The theory's counterexample `R₀(y) = y² − 1` beside the functional of the forward
derivation: with `S(y) = y³/3 − y` the residual is `S'` and the derivative of `½ R₀²` is
`S'' · S'`; it vanishes at `y = 0`, where `S'' = 0` and the residual is `−1`. -/
theorem squared_residual_and_hessian (y : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ 3 / 3 - x) (y ^ 2 - 1) y ∧
    HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * y) y ∧
    HasDerivAt (fun x : ℝ => (x ^ 2 - 1) ^ 2 / 2) (2 * y * (y ^ 2 - 1)) y := by
  refine ⟨?_, ?_, ?_⟩
  · have h := ((hasDerivAt_pow 3 y).div_const 3).sub (hasDerivAt_id' y)
    convert h using 1
    norm_num
  · have h := (hasDerivAt_pow 2 y).sub_const 1
    convert h using 1
    simp
  · have h1 : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * y) y := by
      have h := (hasDerivAt_pow 2 y).sub_const 1
      convert h using 1
      simp
    have h := (h1.pow 2).div_const 2
    convert h using 1
    simp; ring

/-- The theory's example `x² + s`: its restriction to `s = 0` is stationary at `x = 0`, and
its rate in `s` is `1` everywhere: no stationary point in the full space. -/
theorem reduced_stationary_counterexample :
    HasDerivAt (fun x : ℝ => x ^ 2 + (0 : ℝ)) 0 0 ∧
    ∀ x s : ℝ, HasDerivAt (fun σ : ℝ => x ^ 2 + σ) 1 s := by
  constructor
  · have h := (hasDerivAt_pow 2 (0 : ℝ)).add_const (0 : ℝ)
    convert h using 1
    simp
  · intro x s
    have h := (hasDerivAt_id s).const_add (x ^ 2)
    simpa using h

end

end AbstractPhysics.SpacetimeAndScaleGeometry.Derivation
