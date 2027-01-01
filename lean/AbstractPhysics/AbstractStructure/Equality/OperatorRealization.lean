import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Operator realization

Node of the theory: `AbstractStructure.Equality`.
-/

namespace AbstractPhysics.AbstractStructure.Equality

section

open Matrix

variable {n : ℕ}

/-- §4.2: the finite change of `X = UY`: `ΔX = U ΔY + (ΔU) Y + (ΔU) ΔY`. -/
theorem finite_change_formula (U dU : Matrix (Fin n) (Fin n) ℝ) (Y dY : Fin n → ℝ) :
    (U + dU) *ᵥ (Y + dY) - U *ᵥ Y = U *ᵥ dY + dU *ᵥ Y + dU *ᵥ dY := by
  simp only [add_mulVec, mulVec_add]
  abel

/-- §4.2: along differentiable families `U_s`, `Y_s` (differentiable entry by entry) the
derivative of `X_s = U_s Y_s` is `(δU) Y + U δY`. -/
theorem first_variation_product (U : ℝ → Matrix (Fin n) (Fin n) ℝ) (Y : ℝ → Fin n → ℝ)
    (U' : Matrix (Fin n) (Fin n) ℝ) (Y' : Fin n → ℝ) (s : ℝ)
    (hU : ∀ i j, HasDerivAt (fun t => U t i j) (U' i j) s)
    (hY : ∀ j, HasDerivAt (fun t => Y t j) (Y' j) s) (i : Fin n) :
    HasDerivAt (fun t => (U t *ᵥ Y t) i) ((U' *ᵥ Y s) i + (U s *ᵥ Y') i) s := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hU i j).mul (hY j))
  simp only [mulVec, dotProduct]
  convert h using 1
  rw [← Finset.sum_add_distrib]

/-- §4.3: the variation of the residual `AG - UBG`, written out:
`(δA)G + A δG - ((δU)BG + U(δB)G + UB δG) = (A - UB) δG + (δA - U δB) G - (δU) BG`.
Along a family of solutions the left side is zero, which is the tangent condition. -/
theorem tangent_condition (A B U dA dB dU : Matrix (Fin n) (Fin n) ℝ) (G dG : Fin n → ℝ) :
    dA *ᵥ G + A *ᵥ dG - (dU *ᵥ (B *ᵥ G) + U *ᵥ (dB *ᵥ G) + U *ᵥ (B *ᵥ dG))
      = (A - U * B) *ᵥ dG + (dA - U * dB) *ᵥ G - dU *ᵥ (B *ᵥ G) := by
  simp only [sub_mulVec, mulVec_mulVec]
  abel

/-- §4.3: "If this holds for inputs BG spanning the whole space, linearity forces δU = 0." -/
theorem deltaU_zero_of_span (dU : Matrix (Fin n) (Fin n) ℝ) (S : Set (Fin n → ℝ))
    (hS : Submodule.span ℝ S = ⊤) (h : ∀ v ∈ S, dU *ᵥ v = 0) : dU = 0 := by
  have hlin : Matrix.toLin' dU = 0 :=
    LinearMap.ext_on hS (fun v hv => by simpa using h v hv)
  simpa using congrArg LinearMap.toMatrix' hlin

end

end AbstractPhysics.AbstractStructure.Equality
