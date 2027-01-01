import AbstractPhysics.Unification.FurtherStatements.RemainingStatements

/-!
# Tests of the parts of the statements proved by hand

The declarations of `RemainingStatements` are used here on concrete instances. Not used here:
`cross_alternating_nonzero`, which is closed.
-/

open MeasureTheory

namespace PhaseOneTest

open AbstractPhysics.Unification.FurtherStatements
open AbstractPhysics.AbstractStructure.Statistics

/-- The multiplication by the coordinate on the line has no eigenfunction. -/
theorem test_no_eigenfunction (f : ℝ → ℂ) (c : ℂ)
    (h : ∀ᵐ x : ℝ, ((x : ℝ) : ℂ) * f x = c * f x) : ∀ᵐ x : ℝ, f x = 0 :=
  multiplication_no_eigenfunction_of_null_levels volume (fun x => x) f c
    (fun t => by simp) h

/-- The indicator of the positive half line is an eigenfunction of `min x 0` for zero. -/
theorem test_min_zero_eigenfunction (x : ℝ) :
    ((min x 0 : ℝ) : ℂ) * (if x ≤ 0 then (0 : ℂ) else 1) = 0 :=
  min_zero_eigenfunction (fun x => if x ≤ 0 then 0 else 1) (fun x hx => by simp [hx]) x

theorem test_min_zero_no_other_value (ψ : ℝ → ℂ)
    (h : ∀ᵐ x : ℝ, ((min x 0 : ℝ) : ℂ) * ψ x = (-1 : ℂ) * ψ x) : ∀ᵐ x : ℝ, ψ x = 0 :=
  min_zero_no_other_value ψ (-1) (by norm_num) h

theorem test_min_zero_support (ψ : ℝ → ℂ) (h : ∀ᵐ x : ℝ, ((min x 0 : ℝ) : ℂ) * ψ x = 0) :
    ∀ᵐ x : ℝ, x < 0 → ψ x = 0 :=
  min_zero_eigen_support ψ h

theorem test_gaussian_energy :
    (2 : ℝ) ^ 2 * 3 ^ 2 / (4 * Real.pi ^ 2 * 5)
        * ∫ k in Set.Ioi (0 : ℝ), Real.exp (-((7 : ℝ) ^ 2) * k ^ 2)
      = 2 ^ 2 * 3 ^ 2 / (8 * (Real.pi * Real.sqrt Real.pi) * 5 * 7) :=
  gaussian_charge_energy 2 3 5 7 (by norm_num)

/-- Rates `k = 2`, `ν = 3` and step `s = 1`. -/
theorem test_reversal_moments (t : ℝ) :
    HasDerivAt (fun t => (2 : ℝ) * 1 / (2 * 3) * (1 - Real.exp (-(2 * 3) * t)))
      (2 * 1 - 2 * 3 * ((2 : ℝ) * 1 / (2 * 3) * (1 - Real.exp (-(2 * 3) * t)))) t :=
  (reversal_moments 2 1 3 t (by norm_num)).1

theorem test_reversal_late_rate :
    Filter.Tendsto (fun t : ℝ => ((2 : ℝ) * 1 ^ 2 + 2 * 2 * 1 * (2 * 1 / (2 * 3)
        * (1 - Real.exp (-(2 * 3) * t)))) / 2) Filter.atTop
      (nhds ((2 : ℝ) * 1 ^ 2 / 2 + 2 ^ 2 * 1 ^ 2 / (2 * 3))) :=
  reversal_late_rate 2 1 3 (by norm_num)

/-- The label `σ = -1`. -/
theorem test_reversal_generator (x : ℝ) :
    (2 : ℝ) * ((x + 1 * (-1)) ^ 2 - x ^ 2) + 3 * (x ^ 2 - x ^ 2)
      = 2 * 1 ^ 2 + 2 * 2 * 1 * (x * (-1)) :=
  (reversal_generator 2 3 1 x (-1) (by norm_num)).1

theorem test_free_occupation : Real.log (1 + 1 / (1 / (Real.exp 1 - 1))) = 1 :=
  free_occupation_log 1 (by norm_num)

/-- Two levels `0` and `1`: the response of the mean energy to the background. -/
theorem test_mean_energy_response :
    HasDerivAt (fun n => levelMoment (Finset.univ : Finset (Fin 2)) ![0, 1] 1 (2 * n)
        / levelMoment Finset.univ ![0, 1] 0 (2 * n))
      (-(levelMoment (Finset.univ : Finset (Fin 2)) ![0, 1] 2 (2 * 3)
          / levelMoment Finset.univ ![0, 1] 0 (2 * 3)
        - (levelMoment (Finset.univ : Finset (Fin 2)) ![0, 1] 1 (2 * 3)
          / levelMoment Finset.univ ![0, 1] 0 (2 * 3)) ^ 2) * 2) 3 :=
  mean_energy_response Finset.univ Finset.univ_nonempty ![0, 1] 2 3

theorem test_force_variance (v : EuclideanSpace ℝ (Fin 3)) :
    ∑ i : Fin 2, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i
        * ‖((![0, 1] : Fin 2 → ℝ) i) • v
          - (∑ j, (![1 / 4, 3 / 4] : Fin 2 → ℝ) j * (![0, 1] : Fin 2 → ℝ) j) • v‖ ^ 2
      = (∑ i : Fin 2, (![1 / 4, 3 / 4] : Fin 2 → ℝ) i
          * ((![0, 1] : Fin 2 → ℝ) i
            - ∑ j, (![1 / 4, 3 / 4] : Fin 2 → ℝ) j * (![0, 1] : Fin 2 → ℝ) j) ^ 2) * ‖v‖ ^ 2 :=
  force_variance ![1 / 4, 3 / 4] ![0, 1] v

theorem test_comparison_solution (t : ℝ) :
    HasDerivAt (fun t => (3 : ℝ) / 2 * (Real.cosh (Real.sqrt (2 / 5) * t) - 1))
      (3 / 2 * Real.sqrt (2 / 5) * Real.sinh (Real.sqrt (2 / 5) * t)) t :=
  (comparison_solution 5 2 3 t (by norm_num) (by norm_num)).1

/-- The third relation for two labels and the sign `-1`. -/
theorem test_lower_raise (g : (Fin 2 → Fin 2) → ℂ) (x : Fin 2 → Fin 2) :
    lower (0 : Fin 2) (raise (-1) (0 : Fin 2) g) x
      - (-1) * raise (-1) (0 : Fin 2) (lower (0 : Fin 2) g) x = g x := by
  simpa using lower_raise (-1) (0 : Fin 2) 0 g x

/-- Two levels with weights `1/2` and `1/3`, two particles. -/
theorem test_symmetric_sector :
    ∑ s ∈ (Finset.univ : Finset (Fin 2)).sym 2, (s.val.map (![1 / 2, 1 / 3] : Fin 2 → ℝ)).prod
      ≤ (∑ k, (![1 / 2, 1 / 3] : Fin 2 → ℝ) k) ^ 2 :=
  symmetric_sector_le_power _ (by intro k; fin_cases k <;> norm_num) 2

theorem test_partition_le :
    ∑ k : Fin 2, Real.exp (-1 * (![1, 3] : Fin 2 → ℝ) k)
      ≤ ∑ k : Fin 2, Real.exp (-1 * (![0, 2] : Fin 2 → ℝ) k) :=
  partition_le_of_levels_ge ![1, 3] ![0, 2] 1 (by norm_num)
    (by intro k; fin_cases k <;> norm_num)

/-- Two levels `0` and `1` at `β = 1`: the entropy is above `ln 1 = 0`. -/
theorem test_gibbs_entropy_ground :
    Real.log ((Finset.univ.filter fun i : Fin 2 => (![0, 1] : Fin 2 → ℝ) i = 0).card : ℝ)
      < shannon (fun i : Fin 2 => Real.exp (-1 * (![0, 1] : Fin 2 → ℝ) i)
          / ∑ j, Real.exp (-1 * (![0, 1] : Fin 2 → ℝ) j)) :=
  gibbs_entropy_gt_log_ground ![0, 1] 1 0 (by norm_num)
    (by intro i; fin_cases i <;> norm_num) ⟨0, rfl⟩ ⟨1, by norm_num⟩

/-- A constant function is symmetric: the quadratic invariant has the value `15/4` on it. -/
theorem test_quadInv_symmetric (x : Fin 3 → Fin 2) :
    quadInv (fun _ => (1 : ℂ)) x = (15 / 4 : ℂ) * 1 :=
  quadInv_symmetric (fun _ => 1) (fun _ _ => rfl) x

/-- A solution with non-zero values: `a = b = 1`, `V = 0`, `i ∂ₜψ = -∇²ψ` with the values
`∂ₜψ = 2`, `∇²ψ = -2 i` and `∂ₜψ = 3`, `∇²ψ = -3 i`. -/
theorem test_superposition (α β : ℂ) :
    Complex.I * (1 : ℝ) * (α * 2 + β * 3)
      = -(1 : ℝ) * (α * (-2 * Complex.I) + β * (-3 * Complex.I)) + (0 : ℝ) * (α * 5 + β * 7) :=
  schrodinger_superposition 1 1 0 α β 5 7 2 3 (-2 * Complex.I) (-3 * Complex.I)
    (by push_cast; ring) (by push_cast; ring)

/-- The difference of the first two labels: its three exchanges sum to zero, and the
quadratic invariant has the value `3/4` on it. -/
theorem test_quadInv_mixed (x : Fin 3 → Fin 2) :
    quadInv (fun y => (((y 0 : Fin 2) : ℕ) : ℂ) - (((y 1 : Fin 2) : ℕ) : ℂ)) x
      = (3 / 4 : ℂ) * ((((x 0 : Fin 2) : ℕ) : ℂ) - (((x 1 : Fin 2) : ℕ) : ℂ)) :=
  quadInv_mixed _ (fun y => by
    simp only [Function.comp_apply]
    have h01a : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
    have h01b : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
    have h02a : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
    have h02b : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    have h12a : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
    have h12b : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
    rw [h01a, h01b, h02a, h02b, h12a, h12b]
    ring) x

theorem test_gaussian_unbounded :
    Filter.Tendsto (fun w : ℝ => (1 : ℝ) / w) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
  gaussian_charge_energy_unbounded 1 (by norm_num)

/-- A constant function of two labels is symmetric: the two lowerings commute on it. -/
theorem test_lower_lower (x : Fin 0 → Fin 2) :
    lower (0 : Fin 2) (lower (1 : Fin 2) (fun _ : Fin 2 → Fin 2 => (1 : ℂ))) x
      = 1 * lower (1 : Fin 2) (lower (0 : Fin 2) (fun _ : Fin 2 → Fin 2 => (1 : ℂ))) x :=
  lower_lower 1 0 1 (fun _ => 1) (fun _ => by simp) x

/-- The equation of the mean square distance, rates `k = 2`, `ν = 3`, step `1`. -/
theorem test_reversal_second_moment (t : ℝ) :
    HasDerivAt (fun t => ((2 : ℝ) * 1 ^ 2 + 2 ^ 2 * 1 ^ 2 / 3) * t
        - 2 ^ 2 * 1 ^ 2 / (2 * 3 ^ 2) * (1 - Real.exp (-(2 * 3) * t)))
      ((2 : ℝ) * 1 ^ 2 + 2 * 2 * 1 * (2 * 1 / (2 * 3) * (1 - Real.exp (-(2 * 3) * t)))) t :=
  (reversal_moments 2 1 3 t (by norm_num)).2

theorem test_reversal_generator_second (x : ℝ) :
    (2 : ℝ) * ((x + 1 * (-1)) * (-1) - x * (-1)) + 3 * (x * (-(-1)) - x * (-1))
      = 2 * 1 - 2 * 3 * (x * (-1)) :=
  (reversal_generator 2 3 1 x (-1) (by norm_num)).2

/-- The comparison equation `m y'' = L y + ε` for `m = 5`, `L = 2`, `ε = 3`. -/
theorem test_comparison_equation (t : ℝ) :
    HasDerivAt (fun t => (3 : ℝ) / 2 * Real.sqrt (2 / 5) * Real.sinh (Real.sqrt (2 / 5) * t))
      ((2 * ((3 : ℝ) / 2 * (Real.cosh (Real.sqrt (2 / 5) * t) - 1)) + 3) / 5) t :=
  (comparison_solution 5 2 3 t (by norm_num) (by norm_num)).2

/-- At `x = 1` the excess of the mean energy lies between `0` and `1/12`. -/
theorem test_oscillator_excess :
    0 ≤ (1 : ℝ) * (1 / 2 + 1 / (Real.exp 1 - 1)) - 1 ∧
      (1 : ℝ) * (1 / 2 + 1 / (Real.exp 1 - 1)) - 1 ≤ 1 ^ 2 / 12 :=
  oscillator_excess_bounds 1 (by norm_num)

/-- The square: value zero at zero and derivative `2 y`, not negative on `[0, ∞)`. -/
theorem test_nonneg_of_deriv (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x ^ 2 :=
  nonneg_of_deriv_nonneg (fun y => y ^ 2) (fun y => 2 * y)
    (fun y => by simpa using hasDerivAt_pow 2 y) (by norm_num) (fun y hy => by linarith) x hx

end PhaseOneTest
