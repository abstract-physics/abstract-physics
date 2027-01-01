import Mathlib
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Diagonal phases

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset MeasureTheory Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem phase_equation_on_domain {ι : Type*} (E : ι → ℝ) (c : ι → ℂ)
    (hc : Summable fun i => E i ^ 2 * ‖c i‖ ^ 2) :
    Tendsto (fun h : ℝ => ∑' i,
        ‖((Complex.exp (-(Complex.I * (E i * h))) - 1) / h + Complex.I * E i) * c i‖ ^ 2)
      (𝓝[≠] 0) (𝓝 0) := by
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[≠] (0:ℝ))
    (f := fun (h : ℝ) (i : ι) =>
      ‖((Complex.exp (-(Complex.I * (E i * h))) - 1) / h + Complex.I * E i) * c i‖ ^ 2)
    (g := fun _ => (0:ℝ)) (bound := fun i => 4 * (E i ^ 2 * ‖c i‖ ^ 2)) (hc.mul_left 4)
    (fun i => by
      have hg : HasDerivAt (fun h : ℝ => -(Complex.I * ((E i : ℂ) * (h : ℂ)))) (-(Complex.I * E i)) 0 := by
        have h1 : HasDerivAt (fun h : ℝ => (h : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
        have := ((h1.const_mul (E i : ℂ)).const_mul Complex.I).neg
        have e : (fun h : ℝ => -(Complex.I * ((E i : ℂ) * (h : ℂ))))
            = -fun y : ℝ => Complex.I * ((E i : ℂ) * (y : ℂ)) := rfl
        rw [e]
        simpa using this
      have hd : HasDerivAt (fun h : ℝ => Complex.exp (-(Complex.I * ((E i : ℂ) * (h : ℂ)))))
          (-(Complex.I * E i)) 0 := by
        have := hg.cexp
        simpa using this
      have hs := hd.tendsto_slope_zero
      have hs' : Tendsto (fun h : ℝ =>
          (Complex.exp (-(Complex.I * (E i * h))) - 1) / h + Complex.I * E i) (𝓝[≠] 0) (𝓝 0) := by
        have := hs.add_const (Complex.I * E i)
        simp only [zero_add, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, neg_add_cancel] at this
        refine this.congr fun h => ?_
        rw [Complex.real_smul, Complex.ofReal_inv]; ring
      have := ((hs'.mul_const (c i)).norm).pow 2
      simpa using this)
    (Eventually.of_forall fun h i => by
      rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_pow]
      have h1 : ‖(Complex.exp (-(Complex.I * (E i * h))) - 1) / h + Complex.I * E i‖ ≤ 2 * |E i| := by
        have h2 : ‖Complex.exp (-(Complex.I * (E i * h))) - 1‖ ≤ |E i| * |h| := by
          have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(E i * h))
          rw [show -(Complex.I * ((E i : ℂ) * h)) = Complex.I * ((-(E i * h) : ℝ) : ℂ) by push_cast; ring]
          rwa [Real.norm_eq_abs, abs_neg, abs_mul] at this
        have h3 : ‖(Complex.exp (-(Complex.I * (E i * h))) - 1) / h‖ ≤ |E i| := by
          rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
          by_cases hh : h = 0
          · simp [hh]
          · rw [div_le_iff₀ (abs_pos.mpr hh)]; exact h2
        have h4 : ‖Complex.I * (E i : ℂ)‖ = |E i| := by simp
        calc _ ≤ ‖(Complex.exp (-(Complex.I * (E i * h))) - 1) / h‖ + ‖Complex.I * (E i : ℂ)‖ := norm_add_le _ _
          _ ≤ 2 * |E i| := by rw [h4]; linarith
      have h5 : ‖(Complex.exp (-(Complex.I * (E i * h))) - 1) / h + Complex.I * E i‖ ^ 2 ≤ 4 * E i ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow, sq_abs] at this
        linarith
      calc _ ≤ 4 * E i ^ 2 * ‖c i‖ ^ 2 := by gcongr
        _ = 4 * (E i ^ 2 * ‖c i‖ ^ 2) := by ring)
  simpa using key

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Filter Topology

theorem phase_group_law (E t s : ℝ) (c : ℂ) :
    Complex.exp (-(Complex.I * (E * (t + s)))) * c
      = Complex.exp (-(Complex.I * (E * t))) * (Complex.exp (-(Complex.I * (E * s))) * c) := by
  have h : -(Complex.I * ((E : ℂ) * ((t : ℂ) + s))) = -(Complex.I * (E * t)) + -(Complex.I * (E * s)) := by ring
  rw [h, Complex.exp_add]; ring

theorem phase_norm {ι : Type*} (E : ι → ℝ) (t : ℝ) (c : ι → ℂ) :
    (fun i => ‖Complex.exp (-(Complex.I * (E i * t))) * c i‖ ^ 2) = fun i => ‖c i‖ ^ 2 := by
  funext i
  have h2 : ‖Complex.exp (-(Complex.I * (E i * t)))‖ = 1 := by
    rw [show -(Complex.I * ((E i : ℂ) * t)) = ((-(E i * t) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, h2, one_mul]

/-- the heart of strong continuity for a diagonal phase group on `ℓ²` (AQFT §5):
squared differences are dominated by the summable `4 |c_i|²`. -/
theorem phase_strongly_continuous {ι : Type*} (E : ι → ℝ) (c : ι → ℂ)
    (hc : Summable fun i => ‖c i‖ ^ 2) :
    Tendsto (fun t : ℝ => ∑' i, ‖(Complex.exp (-(Complex.I * (E i * t))) - 1) * c i‖ ^ 2)
      (𝓝 0) (𝓝 0) := by
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 (0:ℝ))
    (f := fun (t : ℝ) (i : ι) => ‖(Complex.exp (-(Complex.I * (E i * t))) - 1) * c i‖ ^ 2)
    (g := fun _ => (0:ℝ)) (bound := fun i => 4 * ‖c i‖ ^ 2) (hc.mul_left 4)
    (fun i => by
      have : ContinuousAt (fun t : ℝ =>
          ‖(Complex.exp (-(Complex.I * (E i * t))) - 1) * c i‖ ^ 2) 0 := by fun_prop
      simpa [ContinuousAt] using this.tendsto)
    (Eventually.of_forall fun t i => by
      rw [Real.norm_of_nonneg (by positivity), norm_mul, mul_pow]
      have h1 : ‖Complex.exp (-(Complex.I * (E i * t))) - 1‖ ≤ 2 := by
        have h2 : ‖Complex.exp (-(Complex.I * (E i * t)))‖ = 1 := by
          rw [show -(Complex.I * ((E i : ℂ) * t)) = ((-(E i * t) : ℝ) : ℂ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        calc _ ≤ ‖Complex.exp (-(Complex.I * (E i * t)))‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [h2]; norm_num
      have : ‖Complex.exp (-(Complex.I * (E i * t))) - 1‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (Complex.exp (-(Complex.I * (E i * t))) - 1)]
      gcongr)
  simpa using key

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Filter Topology Polynomial Finset

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- the equation at every time, from the one at nought -/
theorem phase_equation_every_time {ι : Type*} (E : ι → ℝ) (c : ι → ℂ)
    (hc : Summable fun i => E i ^ 2 * ‖c i‖ ^ 2) (t : ℝ) :
    Tendsto (fun h : ℝ => ∑' i,
        ‖((Complex.exp (-(Complex.I * (E i * (t + h)))) - Complex.exp (-(Complex.I * (E i * t)))) / h
          + Complex.I * E i * Complex.exp (-(Complex.I * (E i * t)))) * c i‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  refine (phase_equation_on_domain E c hc).congr fun h => tsum_congr fun i => ?_
  have e : Complex.exp (-(Complex.I * (E i * (t + h))))
      = Complex.exp (-(Complex.I * (E i * t))) * Complex.exp (-(Complex.I * (E i * h))) := by
    rw [← Complex.exp_add]; congr 1; ring
  have n : ‖Complex.exp (-(Complex.I * (E i * t)))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [e, show ((Complex.exp (-(Complex.I * (E i * t))) * Complex.exp (-(Complex.I * (E i * h)))
      - Complex.exp (-(Complex.I * (E i * t)))) / h + Complex.I * E i * Complex.exp (-(Complex.I * (E i * t)))) * c i
      = Complex.exp (-(Complex.I * (E i * t))) * (((Complex.exp (-(Complex.I * (E i * h))) - 1) / h + Complex.I * E i) * c i) by ring,
    norm_mul _ (_ * c i), n, one_mul]

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
