import Entities.FieldTheory

/-! Tests of `Entities.FieldTheory`. -/

namespace EntitiesTest.FieldTheory

open Entities.FieldTheory

example := @closure_gives_reciprocity

/-- `ε₁ = 2`, `ε₂ = 3`, `g = 1`, at `(n, m) = (4, 5)`: the increments are 7 and 7. -/
theorem test_energy_from_increments :
    ((2 : ℝ) * (4 + 1) + 3 * 5 + 1 * (4 + 1) * 5) - (2 * 4 + 3 * 5 + 1 * 4 * 5) = 2 + 1 * 5
    ∧ ((2 : ℝ) * 4 + 3 * (5 + 1) + 1 * 4 * (5 + 1)) - (2 * 4 + 3 * 5 + 1 * 4 * 5) = 3 + 1 * 4 :=
  energy_from_increments 2 3 1 4 5

/-- The theory's check: `E₁₁ = 6` and the mixed difference is `g = 1`. -/
theorem test_mixed_difference :
    ((2 : ℝ) * 1 + 3 * 1 + 1 * 1 * 1) - (2 * 1 + 3 * 0 + 1 * 1 * 0) - (2 * 0 + 3 * 1 + 1 * 0 * 1)
      + (2 * 0 + 3 * 0 + 1 * 0 * 0) = 1 := mixed_difference 2 3 1

theorem test_energy_unbounded_below : ∃ n : ℕ, (2 : ℝ) * n + 3 * n + (-1) * n * n < -1000 :=
  energy_unbounded_below 2 3 (-1) (by norm_num) (-1000)

example := connected_four_point 2 3 1 Real.pi 1
example := connected_vanishes_without_coupling 2 3 Real.pi 1

theorem test_collective_term_bound : (3 : ℝ) * 7 ≤ 10 ^ 2 / 4 := collective_term_bound 3 7 10 (by norm_num)

theorem test_form_norms_equivalent :
    (2 : ℝ) + 5 ≤ 2 + (5 + 3) ∧ (2 : ℝ) + (5 + 3) ≤ (1 + 2) * (2 + 5) :=
  form_norms_equivalent 2 5 3 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Strengths `γ = 1`, `L = 2` read at `r = 1` and `r = 1/2`: readings 3 and 2. -/
theorem test_two_distances : (2 : ℝ) = (3 - 2) / (1 - 1 / 2) ∧ (1 : ℝ) = (1 * 2 - 1 / 2 * 3) / (1 - 1 / 2) :=
  two_distances 1 2 1 (1 / 2) 3 2 (by norm_num) (by norm_num) (by norm_num)

end EntitiesTest.FieldTheory

#print axioms Entities.FieldTheory.connected_four_point
#print axioms Entities.FieldTheory.energy_unbounded_below
#print axioms Entities.FieldTheory.two_distances
