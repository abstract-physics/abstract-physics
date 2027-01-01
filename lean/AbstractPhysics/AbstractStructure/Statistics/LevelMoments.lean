import Mathlib

/-!
# Level moments

Node of the theory: `AbstractStructure.Statistics`.
-/

namespace AbstractPhysics.AbstractStructure.Statistics

section

open Matrix Finset

open scoped ComplexOrder MatrixOrder

variable {ι : Type*}

/-- The moment of order `k` of the energies with the weights `exp (−b E)`, not normalized. -/
noncomputable def levelMoment (s : Finset ι) (E : ι → ℝ) (k : ℕ) (b : ℝ) : ℝ :=
  ∑ i ∈ s, E i ^ k * Real.exp (-b * E i)

/-- The derivative of the moment of order `k` in the parameter is minus the moment of order `k + 1`. -/
theorem moment_deriv (s : Finset ι) (E : ι → ℝ) (k : ℕ) (β : ℝ) :
    HasDerivAt (levelMoment s E k) (-levelMoment s E (k + 1) β) β := by
  have h : HasDerivAt (fun b => ∑ i ∈ s, E i ^ k * Real.exp (-b * E i))
      (∑ i ∈ s, E i ^ k * (Real.exp (-β * E i) * (-E i))) β := by
    apply HasDerivAt.fun_sum
    intro i _
    have h1 : HasDerivAt (fun b : ℝ => -b * E i) (-E i) β := by
      have := ((hasDerivAt_id β).neg).mul_const (E i)
      simpa using this
    exact h1.exp.const_mul (E i ^ k)
  have e : levelMoment s E k = fun b => ∑ i ∈ s, E i ^ k * Real.exp (-b * E i) := rfl
  rw [e]
  convert h using 1
  unfold levelMoment
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- II.08.T01, assembled for finitely many levels. With `Z` the moment of order nought and
`U = M₁ / Z`: `Z` is positive; the derivative of `log Z` is `−U`; the derivative of `U` is minus the
variance `M₂ / Z − U²`; and the variance is not negative. -/
theorem finite_levels_assembled (s : Finset ι) (hs : s.Nonempty) (E : ι → ℝ) (β : ℝ) :
    0 < levelMoment s E 0 β ∧
    HasDerivAt (fun b => Real.log (levelMoment s E 0 b))
      (-(levelMoment s E 1 β / levelMoment s E 0 β)) β ∧
    HasDerivAt (fun b => levelMoment s E 1 b / levelMoment s E 0 b)
      (-(levelMoment s E 2 β / levelMoment s E 0 β
        - (levelMoment s E 1 β / levelMoment s E 0 β) ^ 2)) β ∧
    levelMoment s E 2 β / levelMoment s E 0 β - (levelMoment s E 1 β / levelMoment s E 0 β) ^ 2
      = (∑ i ∈ s, Real.exp (-β * E i) * (E i - levelMoment s E 1 β / levelMoment s E 0 β) ^ 2)
        / levelMoment s E 0 β ∧
    0 ≤ levelMoment s E 2 β / levelMoment s E 0 β
        - (levelMoment s E 1 β / levelMoment s E 0 β) ^ 2 := by
  have hZ : 0 < levelMoment s E 0 β := by
    unfold levelMoment
    apply Finset.sum_pos
    · intro i _
      have := Real.exp_pos (-β * E i)
      simpa using this
    · exact hs
  have d0 := moment_deriv s E 0 β
  have d1 := moment_deriv s E 1 β
  have ident : levelMoment s E 2 β / levelMoment s E 0 β
        - (levelMoment s E 1 β / levelMoment s E 0 β) ^ 2
      = (∑ i ∈ s, Real.exp (-β * E i) * (E i - levelMoment s E 1 β / levelMoment s E 0 β) ^ 2)
        / levelMoment s E 0 β := by
    set Z := levelMoment s E 0 β with hZdef
    set A := levelMoment s E 1 β with hAdef
    set B := levelMoment s E 2 β with hBdef
    have key : ∑ i ∈ s, Real.exp (-β * E i) * (E i - A / Z) ^ 2 = B - 2 * (A / Z) * A + (A / Z) ^ 2 * Z := by
      rw [hZdef, hAdef, hBdef]
      unfold levelMoment
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [key]
    field_simp
    ring
  refine ⟨hZ, ?_, ?_, ident, ?_⟩
  · have h := d0.log hZ.ne'
    convert h using 1
    ring
  · have h := d1.div d0 hZ.ne'
    convert h using 1
    field_simp
    ring
  · rw [ident]
    exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hZ.le

end

end AbstractPhysics.AbstractStructure.Statistics

namespace AbstractPhysics.AbstractStructure.Statistics

section

open Finset

variable {ι : Type*}

/-- Where two of the levels differ, the variance of the energy in the Gibbs weights is positive, for
every value of the parameter. -/
theorem variance_pos (s : Finset ι) (E : ι → ℝ) (β : ℝ) (h : ∃ i ∈ s, ∃ j ∈ s, E i ≠ E j) :
    0 < levelMoment s E 2 β / levelMoment s E 0 β
        - (levelMoment s E 1 β / levelMoment s E 0 β) ^ 2 := by
  obtain ⟨i, hi, j, hj, hij⟩ := h
  have hs : s.Nonempty := ⟨i, hi⟩
  obtain ⟨hZ, -, -, ident, -⟩ := finite_levels_assembled s hs E β
  rw [ident]
  apply div_pos _ hZ
  have hne : ∃ l ∈ s, E l ≠ levelMoment s E 1 β / levelMoment s E 0 β := by
    by_contra hall
    have hi' : E i = levelMoment s E 1 β / levelMoment s E 0 β := by
      by_contra hne
      exact hall ⟨i, hi, hne⟩
    have hj' : E j = levelMoment s E 1 β / levelMoment s E 0 β := by
      by_contra hne
      exact hall ⟨j, hj, hne⟩
    exact hij (hi'.trans hj'.symm)
  obtain ⟨l, hl, hlne⟩ := hne
  apply Finset.sum_pos'
  · intro m _
    exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  · exact ⟨l, hl, mul_pos (Real.exp_pos _) (by positivity)⟩

end

end AbstractPhysics.AbstractStructure.Statistics
