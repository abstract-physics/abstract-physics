import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Part
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.PowerSeries.Exp
import AbstractPhysics.AbstractStructure.Dynamics.LinearEvolution

/-!
# Liouville and open populations

Node of the theory: `ClassicalPhysics.StatisticalMechanics`.
-/

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

open AbstractPhysics.AbstractStructure.Dynamics

section

set_option linter.style.longLine false

open Polynomial

open MvPolynomial

/-- The two actions of the row of classical statistical mechanics on a density history
`f(t, q, p)` (variables `0, 1, 2`), for `H = p²`: `∂_t f` and `−{f, H}`. -/
noncomputable def liouA (f : MvPolynomial (Fin 3) ℚ) : MvPolynomial (Fin 3) ℚ := pderiv 0 f

noncomputable def liouB (f : MvPolynomial (Fin 3) ℚ) : MvPolynomial (Fin 3) ℚ :=
  -(pderiv 1 f * pderiv 2 (X 2 * X 2) - pderiv 2 f * pderiv 1 (X 2 * X 2))

/-- M2-X004. The density `f = p` is stationary and satisfies the row. -/
theorem liouville_solution : liouA (X 2) = liouB (X 2) := by
  unfold liouA liouB
  simp [pderiv_X, Pi.single_apply]

/-- M2-X004. The density `f = q` does not: `∂_t q = 0` while `−{q, p²} = −2p`. -/
theorem liouville_nonsolution : liouA (X 1) ≠ liouB (X 1) := by
  unfold liouA liouB
  intro h
  have h1 := congrArg (MvPolynomial.eval fun _ => (1 : ℚ)) h
  simp [pderiv_X, Derivation.leibniz] at h1
  norm_num at h1

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

open AbstractPhysics.AbstractStructure.Dynamics

section

set_option linter.style.longLine false

open Polynomial

open PowerSeries

/-- The two actions of the row of open statistical dynamics on a history of two populations
`(r₀, r₁)`: the derivative, and the generator of decay from level 1 to level 0 at rate `γ`. -/
noncomputable def openA (r : ℚ⟦X⟧ × ℚ⟦X⟧) : ℚ⟦X⟧ × ℚ⟦X⟧ :=
  (PowerSeries.derivative r.1, PowerSeries.derivative r.2)

noncomputable def openB (γ : ℚ) (r : ℚ⟦X⟧ × ℚ⟦X⟧) : ℚ⟦X⟧ × ℚ⟦X⟧ := (γ • r.2, (-γ) • r.2)

/-- M2-X004. The generator conserves the total population. -/
theorem open_generator_trace (γ : ℚ) (r : ℚ⟦X⟧ × ℚ⟦X⟧) : (openB γ r).1 + (openB γ r).2 = 0 := by
  simp [openB]

/-- M2-X004. The history `r₁ = e^{−γt}`, `r₀ = 1 − e^{−γt}` satisfies the row. -/
theorem open_solution (γ : ℚ) :
    openA (1 - rescale (-γ) (exp ℚ), rescale (-γ) (exp ℚ))
      = openB γ (1 - rescale (-γ) (exp ℚ), rescale (-γ) (exp ℚ)) := by
  unfold openA openB
  have h := evolution_solution (F := ℚ) (-γ)
  ext1
  · simp only
    rw [map_sub, h]
    have h1 : PowerSeries.derivative (1 : ℚ⟦X⟧) = 0 := by
      ext n; simp [PowerSeries.coeff_derivative, PowerSeries.coeff_one]
    rw [h1, zero_sub, neg_smul, neg_neg]
  · simp only
    exact h

/-- M2-X004. The constant history `(0, 1)` does not satisfy it when `γ ≠ 0`. -/
theorem open_nonsolution (γ : ℚ) (hγ : γ ≠ 0) : openA (0, 1) ≠ openB γ (0, 1) := by
  unfold openA openB
  intro h
  have h2 := congrArg Prod.snd h
  simp only at h2
  have h0 := congrArg (coeff 0) h2
  simp at h0
  exact hγ h0

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics
