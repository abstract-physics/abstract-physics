import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Mass from rest energy

Node of the theory: `SpacetimePhysics.MassAndInertia`.
-/

namespace AbstractPhysics.SpacetimePhysics.MassAndInertia

section

theorem mass_difference_from_rest_energies (C c m₁ m₂ E₁ E₂ : ℝ) (hc : c ≠ 0)
    (h1 : E₁ = C + m₁ * c ^ 2) (h2 : E₂ = C + m₂ * c ^ 2) : |m₁ - m₂| = |E₁ - E₂| / c ^ 2 := by
  have hc2 : (0 : ℝ) < c ^ 2 := by positivity
  rw [h1, h2, show C + m₁ * c ^ 2 - (C + m₂ * c ^ 2) = (m₁ - m₂) * c ^ 2 by ring, abs_mul,
    abs_of_pos hc2, mul_div_assoc, div_self hc2.ne', mul_one]

theorem M4_iff_positive_difference (m₁ m₂ : ℝ) : m₁ ≠ m₂ ↔ 0 < |m₁ - m₂| := by
  rw [abs_pos, sub_ne_zero]

end

end AbstractPhysics.SpacetimePhysics.MassAndInertia
