import Mathlib

/-!
# Finite reservoir

Node of the theory: `ClassicalPhysics.StatisticalMechanics`.
-/

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset

/-- The gap of the counted ratio to the reservoir's ratio, for the binomial weights themselves. -/
theorem counted_ratio_gap (M n k : ℕ) (hk : k < n) (hn : n < M) :
    (n : ℝ) / (M - n) - (M.choose (n - (k + 1)) : ℝ) / M.choose (n - k)
      = (k * M + n) / ((M - n) * (M - n + k + 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + k + 1 := ⟨n - k - 1, by omega⟩
  have e1 : j + k + 1 - (k + 1) = j := by omega
  have e2 : j + k + 1 - k = j + 1 := by omega
  rw [e1, e2]
  have hc : (0 : ℝ) < M.choose (j + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h := Nat.choose_succ_right_eq M j
  have h' : (M.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = M.choose j * ((M : ℝ) - j) := by
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast [Nat.cast_sub (show j ≤ M by omega)] at this
    exact this
  have hM : (j : ℝ) + k + 1 < M := by exact_mod_cast hn
  have a1 : (M : ℝ) - ((j : ℝ) + k + 1) ≠ 0 := by linarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have a2 : (M : ℝ) - j ≠ 0 := by linarith
  have r : (M.choose j : ℝ) / M.choose (j + 1) = ((j : ℝ) + 1) / ((M : ℝ) - j) := by
    rw [div_eq_div_iff hc.ne' a2]; linarith
  rw [r]; push_cast
  have a3 : (M : ℝ) - ((j : ℝ) + k + 1) + k + 1 = M - j := by ring
  rw [a3]; field_simp; ring

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset

/-- (P11, st. 2, free of the choice of `β`) Successive ratios of the counted weights differ by
`(M + 1)/((M − n + k + 1)(M − n + k + 2)) ≠ 0`: for a finite reservoir no constant ratio fits. -/
theorem reservoir_ratio_not_constant (M n k : ℝ) (h1 : 0 < M - n + k + 1) :
    (n - k) / (M - n + k + 1) - (n - k - 1) / (M - n + k + 2)
      = (M + 1) / ((M - n + k + 1) * (M - n + k + 2)) := by
  have h2 : 0 < M - n + k + 2 := by linarith
  field_simp; ring

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset

theorem reservoir_ratio (M j : ℕ) (hj : j < M) :
    (M.choose j : ℝ) / M.choose (j + 1) = ((j : ℝ) + 1) / ((M : ℝ) - j) := by
  have h := Nat.choose_succ_right_eq M j
  have hc : (0 : ℝ) < M.choose (j + 1) := by exact_mod_cast Nat.choose_pos hj
  have hm : (0 : ℝ) < (M : ℝ) - j := by exact_mod_cast (sub_pos.mpr (by exact_mod_cast hj : (j : ℝ) < M))
  have h' : (M.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = M.choose j * ((M : ℝ) - j) := by
    have := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast [Nat.cast_sub hj.le] at this
    exact this
  rw [div_eq_div_iff hc.ne' hm.ne']; linarith

theorem reservoir_ratio_gap (M n k : ℝ) (h1 : 0 < M - n) (h2 : 0 < M - n + k + 1) :
    n / (M - n) - (n - k) / (M - n + k + 1) = (k * M + n) / ((M - n) * (M - n + k + 1)) := by
  field_simp; ring

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics
