import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Reading of records

Node of the theory: `AbstractStructure.DiscreteAndContinuous`.
-/

namespace AbstractPhysics.AbstractStructure.DiscreteAndContinuous.RealReading

section

open Finset

/-- The term of index `j`. -/
noncomputable def term (ω : ℕ → Bool) (j : ℕ) : ℝ := if ω j then (1 / 2 : ℝ) ^ (j + 1) else 0

theorem term_nonneg (ω : ℕ → Bool) (j : ℕ) : 0 ≤ term ω j := by
  unfold term; split_ifs <;> positivity

theorem term_le (ω : ℕ → Bool) (j : ℕ) : term ω j ≤ (1 / 2 : ℝ) ^ (j + 1) := by
  unfold term; split_ifs
  · exact le_rfl
  · positivity

theorem summable_geom : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1)) := by
  have := summable_geometric_two
  simpa [pow_succ] using this.mul_right (1 / 2 : ℝ)

theorem summable_term (ω : ℕ → Bool) : Summable (term ω) :=
  Summable.of_nonneg_of_le (term_nonneg ω) (term_le ω) summable_geom

/-- The reading of the whole record, the theory's (8). -/
noncomputable def R (ω : ℕ → Bool) : ℝ := ∑' j, term ω j

/-- The reading of the first `n` symbols, the theory's `r_n`. -/
noncomputable def r (ω : ℕ → Bool) (n : ℕ) : ℝ := ∑ j ∈ range n, term ω j

theorem tail_geom (n : ℕ) : ∑' j, (1 / 2 : ℝ) ^ (j + n + 1) = (1 / 2 : ℝ) ^ n := by
  have h : ∀ j : ℕ, (1 / 2 : ℝ) ^ (j + n + 1) = (1 / 2) ^ n * (1 / 2) * (1 / 2) ^ j := by
    intro j; ring
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_two]
  ring

/-- The theory's (8): `0 ≤ R − r_n ≤ 2^{-n}`. -/
theorem reading_bound (ω : ℕ → Bool) (n : ℕ) : 0 ≤ R ω - r ω n ∧ R ω - r ω n ≤ (1 / 2 : ℝ) ^ n := by
  have hs := summable_term ω
  have hsplit : R ω = r ω n + ∑' j, term ω (j + n) := by
    unfold R r
    exact (Summable.sum_add_tsum_nat_add n hs).symm
  have htail : Summable (fun j => term ω (j + n)) := (summable_nat_add_iff n).mpr hs
  have hgeo : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + n + 1)) := by
    have := (summable_nat_add_iff n).mpr summable_geom
    simpa using this
  constructor
  · rw [hsplit]; simp only [add_sub_cancel_left]
    exact tsum_nonneg (fun j => term_nonneg ω (j + n))
  · rw [hsplit]; simp only [add_sub_cancel_left]
    calc ∑' j, term ω (j + n) ≤ ∑' j, (1 / 2 : ℝ) ^ (j + n + 1) :=
          Summable.tsum_le_tsum (fun j => term_le ω (j + n)) htail hgeo
      _ = (1 / 2 : ℝ) ^ n := tail_geom n

/-- The reading lies in the closed interval. -/
theorem reading_mem (ω : ℕ → Bool) : 0 ≤ R ω ∧ R ω ≤ 1 := by
  have h := reading_bound ω 0
  simp [r] at h
  exact h

/-- Two records that agree on the first `n` symbols have readings within `2^{-n}`. -/
theorem reading_close (ω η : ℕ → Bool) (n : ℕ) (h : ∀ j < n, ω j = η j) :
    |R ω - R η| ≤ (1 / 2 : ℝ) ^ n := by
  have hr : r ω n = r η n := by
    unfold r; apply Finset.sum_congr rfl
    intro j hj; unfold term; rw [h j (Finset.mem_range.mp hj)]
  have h1 := reading_bound ω n
  have h2 := reading_bound η n
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Splitting the reading after the first `n` symbols. -/
theorem reading_split (ω : ℕ → Bool) (n : ℕ) : R ω = r ω n + ∑' j, term ω (j + n) := by
  unfold R r
  exact (Summable.sum_add_tsum_nat_add n (summable_term ω)).symm

/-- A tail of ones reads `2^{-n}`; a tail of noughts reads nought. -/
theorem tail_ones (ω : ℕ → Bool) (n : ℕ) (h : ∀ j, n ≤ j → ω j = true) :
    ∑' j, term ω (j + n) = (1 / 2 : ℝ) ^ n := by
  have : ∀ j, term ω (j + n) = (1 / 2 : ℝ) ^ (j + n + 1) := by
    intro j; unfold term; rw [h (j + n) (Nat.le_add_left n j)]; simp
  simp_rw [this]; exact tail_geom n

theorem tail_zeros (ω : ℕ → Bool) (n : ℕ) (h : ∀ j, n ≤ j → ω j = false) :
    ∑' j, term ω (j + n) = 0 := by
  have : ∀ j, term ω (j + n) = 0 := by
    intro j; unfold term; rw [h (j + n) (Nat.le_add_left n j)]; simp
  simp_rw [this]; exact tsum_zero

/-- The theory's (10), the direction from the pair to the equality: the records
`w 0 1 1 1 …` and `w 1 0 0 0 …` have the same reading. -/
theorem boundary_pair_same_reading (ω η : ℕ → Bool) (k : ℕ) (hw : ∀ j < k, ω j = η j)
    (h0 : ω k = false) (h1 : η k = true) (hω : ∀ j, k + 1 ≤ j → ω j = true)
    (hη : ∀ j, k + 1 ≤ j → η j = false) : R ω = R η := by
  have hr : r ω k = r η k := by
    unfold r; apply Finset.sum_congr rfl
    intro j hj; unfold term; rw [hw j (Finset.mem_range.mp hj)]
  rw [reading_split ω (k + 1), reading_split η (k + 1), tail_ones ω (k + 1) hω, tail_zeros η (k + 1) hη]
  unfold r at *
  rw [Finset.sum_range_succ, Finset.sum_range_succ, hr]
  unfold term
  rw [h0, h1]
  simp

/-- The records of all ones and of all noughts read one and nought. -/
theorem reading_all_ones : R (fun _ => true) = 1 := by
  rw [reading_split _ 0, tail_ones _ 0 (fun _ _ => rfl)]; simp [r]

theorem reading_all_zeros : R (fun _ => false) = 0 := by
  rw [reading_split _ 0, tail_zeros _ 0 (fun _ _ => rfl)]; simp [r]

end

end AbstractPhysics.AbstractStructure.DiscreteAndContinuous.RealReading
