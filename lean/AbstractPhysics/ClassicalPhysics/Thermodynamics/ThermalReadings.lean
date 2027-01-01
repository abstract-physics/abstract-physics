import Mathlib
import AbstractPhysics.AbstractStructure.Statistics.LevelMoments

/-!
# Thermal readings

Node of the theory: `ClassicalPhysics.Thermodynamics`.
-/

namespace AbstractPhysics.ClassicalPhysics.Thermodynamics

open AbstractPhysics.AbstractStructure.Statistics

section

open Finset

variable {ι : Type*}

/-- Where two of the levels differ, the mean energy of the Gibbs weights decreases strictly with the
parameter. -/
theorem mean_energy_strictAnti (s : Finset ι) (E : ι → ℝ) (h : ∃ i ∈ s, ∃ j ∈ s, E i ≠ E j) :
    StrictAnti (fun b => levelMoment s E 1 b / levelMoment s E 0 b) := by
  have hs : s.Nonempty := by
    obtain ⟨i, hi, -⟩ := h
    exact ⟨i, hi⟩
  apply strictAnti_of_deriv_neg
  intro β
  have hd := (finite_levels_assembled s hs E β).2.2.1
  rw [hd.deriv]
  have := variance_pos s E β h
  linarith

/-- So the mean energy fixes the parameter: on the Gibbs family of given levels the reading of the mean
energy has an inverse. -/
theorem beta_of_mean_energy (s : Finset ι) (E : ι → ℝ) (h : ∃ i ∈ s, ∃ j ∈ s, E i ≠ E j) (β₁ β₂ : ℝ)
    (hU : levelMoment s E 1 β₁ / levelMoment s E 0 β₁ = levelMoment s E 1 β₂ / levelMoment s E 0 β₂) :
    β₁ = β₂ :=
  (mean_energy_strictAnti s E h).injective hU

/-- Off the Gibbs family the pair (mean energy, entropy) does not fix the weights: on the four levels
`0, 1, 2, 3`, all different, the weights `(3, 1, 2, 4) / 10` and `(1, 3, 4, 2) / 10` are different, are
normalized, and have the same mean energy and the same entropy. -/
theorem thermal_reading_not_injective :
    let E : Fin 4 → ℝ := ![0, 1, 2, 3]
    let p : Fin 4 → ℝ := ![3 / 10, 1 / 10, 2 / 10, 4 / 10]
    let q : Fin 4 → ℝ := ![1 / 10, 3 / 10, 4 / 10, 2 / 10]
    p ≠ q ∧ ∑ i, p i = 1 ∧ ∑ i, q i = 1 ∧ ∑ i, p i * E i = ∑ i, q i * E i ∧
      ∑ i, Real.negMulLog (p i) = ∑ i, Real.negMulLog (q i) := by
  intro E p q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    norm_num [p, q] at this
  · simp [p, Fin.sum_univ_four]
    norm_num
  · simp [q, Fin.sum_univ_four]
    norm_num
  · simp [p, q, E, Fin.sum_univ_four]
    norm_num
  · simp only [p, q, Fin.sum_univ_four]
    simp
    ring

/-- The pair of thermal readings of a set of weights on four levels: mean energy and entropy. -/
noncomputable def thermalReading (E p : Fin 4 → ℝ) : ℝ × ℝ :=
  (∑ i, p i * E i, ∑ i, Real.negMulLog (p i))

/-- For the step that exchanges the weights of the first two levels (one to one on the levels; it changes
the mean energy, so it is a driven step) the pair of readings has no evolution of its own: no map of
pairs gives the readings after the step from the readings before it, for all positive normalized
weights on the levels `0, 1, 2, 3`. -/
theorem thermal_reading_no_evolution :
    ¬ ∃ V : ℝ × ℝ → ℝ × ℝ, ∀ p : Fin 4 → ℝ, (∀ i, 0 < p i) → ∑ i, p i = 1 →
      thermalReading ![0, 1, 2, 3] (p ∘ Equiv.swap 0 1) = V (thermalReading ![0, 1, 2, 3] p) := by
  rintro ⟨V, h⟩
  have a := h ![3 / 10, 1 / 10, 2 / 10, 4 / 10] (by intro i; fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_four]; norm_num)
  have b := h ![1 / 10, 3 / 10, 4 / 10, 2 / 10] (by intro i; fin_cases i <;> norm_num)
    (by simp [Fin.sum_univ_four]; norm_num)
  have e : thermalReading ![0, 1, 2, 3] ![3 / 10, 1 / 10, 2 / 10, 4 / 10]
      = thermalReading ![0, 1, 2, 3] ![1 / 10, 3 / 10, 4 / 10, 2 / 10] := by
    unfold thermalReading
    apply Prod.ext
    · simp [Fin.sum_univ_four]; norm_num
    · simp [Fin.sum_univ_four]; ring
  rw [e] at a
  have c := congrArg Prod.fst (a.trans b.symm)
  have s2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have s3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  simp [thermalReading, Fin.sum_univ_four, s2, s3] at c
  norm_num at c

/-- On the Gibbs family of given levels, two of them different, every change of the parameter induces a
change of the mean energy: because the reading is one to one, it intertwines any evolution of the family
with an evolution of its values. -/
theorem gibbs_reading_induces_evolution (s : Finset ι) (E : ι → ℝ) (h : ∃ i ∈ s, ∃ j ∈ s, E i ≠ E j)
    (step : ℝ → ℝ) :
    ∃ V : ℝ → ℝ, ∀ β, levelMoment s E 1 (step β) / levelMoment s E 0 (step β)
      = V (levelMoment s E 1 β / levelMoment s E 0 β) := by
  have hinj := (mean_energy_strictAnti s E h).injective
  refine ⟨fun u => levelMoment s E 1 (step (Function.invFun
    (fun b => levelMoment s E 1 b / levelMoment s E 0 b) u))
      / levelMoment s E 0 (step (Function.invFun
    (fun b => levelMoment s E 1 b / levelMoment s E 0 b) u)), fun β => ?_⟩
  have e := Function.leftInverse_invFun hinj β
  simp only at e ⊢
  rw [e]

end

end AbstractPhysics.ClassicalPhysics.Thermodynamics
