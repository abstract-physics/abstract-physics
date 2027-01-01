import PhaseOne.TimeAverage
import PhaseOne.JointLabels

namespace PhaseOneTest

open PhaseOne

/-- A concrete resolution: the coordinate projections on three points. -/
def coordP (i : Fin 3) : Matrix (Fin 3) (Fin 3) ℚ := Matrix.diagonal fun k => if k = i then 1 else 0

theorem test_trace_block (ρ : Matrix (Fin 3) (Fin 3) ℚ) (i : Fin 3) :
    (coordP i * ρ * coordP i).trace = (ρ * coordP i).trace :=
  trace_block coordP ρ coordinate_resolution i

theorem test_dephase_reads_functions (ρ : Matrix (Fin 3) (Fin 3) ℚ) (f : Fin 3 → ℚ) :
    (dephase coordP ρ * ∑ j, f j • coordP j).trace = ∑ i, f i * (ρ * coordP i).trace :=
  dephase_reads_functions coordP ρ f coordinate_resolution

theorem coordP_trace (i : Fin 3) : (coordP i).trace ≠ 0 := by
  fin_cases i <;> simp [coordP, Matrix.trace, Fin.sum_univ_three]

theorem test_statState_reads_functions (ρ : Matrix (Fin 3) (Fin 3) ℚ) (f : Fin 3 → ℚ) :
    (statState coordP ρ * ∑ j, f j • coordP j).trace = ∑ i, f i * (ρ * coordP i).trace :=
  statState_reads_functions coordP ρ f coordinate_resolution coordP_trace

theorem test_dephase_eq_statState (ρ : Matrix (Fin 3) (Fin 3) ℚ) (c : Fin 3 → ℚ)
    (hblock : ∀ i, coordP i * ρ * coordP i = c i • coordP i) : dephase coordP ρ = statState coordP ρ :=
  dephase_eq_statState_of_scalar_blocks coordP ρ c coordinate_resolution coordP_trace hblock

theorem test_dephase_commutes (ρ : Matrix (Fin 3) (Fin 3) ℚ) :
    coordP 1 * dephase coordP ρ = dephase coordP ρ * coordP 1 :=
  dephase_commutes coordP ρ coordinate_resolution 1

theorem test_dephase_ne_statState_example :
    (dephase (fun _ : Unit => (1 : Matrix (Fin 2) (Fin 2) ℚ)) !![1, 0; 0, 0] * !![1, 0; 0, 0]).trace
      ≠ (statState (fun _ : Unit => (1 : Matrix (Fin 2) (Fin 2) ℚ)) !![1, 0; 0, 0] * !![1, 0; 0, 0]).trace := by
  rw [dephase_ne_statState_example.1, dephase_ne_statState_example.2]
  norm_num

theorem test_time_average_bound :
    ‖(1 / ((10 : ℝ) : ℂ)) * ∫ t in (0 : ℝ)..10, Complex.exp ((((3 : ℝ) : ℂ) * Complex.I) * t)‖ ≤ 2 / (10 * |(3 : ℝ)|) :=
  time_average_bound 3 10 (by norm_num) (by norm_num)

theorem test_cycle_time_average (f : ZMod 5 → ℝ) : ∑ k : ZMod 5, f (2 + k) = ∑ y, f y :=
  cycle_time_average 5 f 2

theorem test_entropy_max_uniform (p : Fin 3 → ℝ) (hp : ∀ i, 0 ≤ p i) :
    ∑ i, Real.negMulLog (p i) ≤ (3 : ℕ) * Real.negMulLog ((∑ i, p i) / (3 : ℕ)) :=
  entropy_max_uniform (by norm_num) p hp

theorem test_agree_on_scalar_compressions (ρ A : Matrix (Fin 3) (Fin 3) ℚ) (a : Fin 3 → ℚ)
    (hA : ∀ i, coordP i * A * coordP i = a i • coordP i) :
    (dephase coordP ρ * A).trace = (statState coordP ρ * A).trace := by
  obtain ⟨h1, h2⟩ := agree_on_scalar_compressions coordP ρ A a coordinate_resolution coordP_trace hA
  rw [h1, h2]

end PhaseOneTest
#print axioms PhaseOne.trace_block
#print axioms PhaseOne.dephase_reads_functions
#print axioms PhaseOne.statState_reads_functions
#print axioms PhaseOne.dephase_eq_statState_of_scalar_blocks
#print axioms PhaseOne.dephase_commutes
#print axioms PhaseOne.dephase_ne_statState_example
#print axioms PhaseOne.time_average_bound
#print axioms PhaseOne.cycle_time_average
#print axioms PhaseOne.entropy_max_uniform
#print axioms PhaseOne.agree_on_scalar_compressions
