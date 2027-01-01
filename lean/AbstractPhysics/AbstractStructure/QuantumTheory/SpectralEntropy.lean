import AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates
import Mathlib

/-!
# Spectral entropy

Node of the theory: `AbstractStructure.QuantumTheory`.
-/

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Matrix

open scoped ComplexOrder

universe u

variable {n m κ : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Fintype κ]

/-- The entropy read from the spectrum. -/
noncomputable def entropy (ρ : Matrix n n ℂ) : ℝ := (ρ.charpoly.roots.map fun z => Real.negMulLog z.re).sum

theorem entropy_eigenvalues (ρ : Matrix n n ℂ) (h : ρ.IsHermitian) :
    entropy ρ = ∑ i, Real.negMulLog (h.eigenvalues i) := by
  rw [entropy, h.roots_charpoly_eq_eigenvalues]; simp

theorem entropy_unitary (U ρ : Matrix n n ℂ) (hU : U * Uᴴ = 1) : entropy (U * ρ * Uᴴ) = entropy ρ := by
  rw [entropy, unitary_conj_charpoly U ρ hU, entropy]

end

end AbstractPhysics.AbstractStructure.QuantumTheory
