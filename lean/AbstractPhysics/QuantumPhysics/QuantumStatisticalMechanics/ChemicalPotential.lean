import Mathlib
import AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.ModePartition
import AbstractPhysics.ClassicalPhysics.StatisticalMechanics.ExchangeProcesses

/-!
# Chemical potential

Node of the theory: `QuantumPhysics.QuantumStatisticalMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

open AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset

theorem grand_mode_summable_iff (β ε μ : ℝ) (hβ : 0 < β) :
    (Summable fun n : ℕ => Real.exp (-(β * (ε - μ) * n))) ↔ μ < ε := by
  constructor
  · intro h
    by_contra hne
    have hx : β * (ε - μ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ.le (by linarith)
    exact partition_diverges_of_nonpos _ hx h
  · intro h
    exact free_mode_summable _ (mul_pos hβ (by linarith))

theorem grand_bose_mode (β ε μ : ℝ) (hβ : 0 < β) (h : μ < ε) :
    ∑' n : ℕ, Real.exp (-(β * (ε - μ) * n)) = (1 - Real.exp (-(β * (ε - μ))))⁻¹ :=
  free_mode_partition _ (mul_pos hβ (by linarith))

theorem grand_bose_occupation (β ε μ : ℝ) (hβ : 0 < β) (h : μ < ε) :
    (∑' n : ℕ, (n : ℝ) * Real.exp (-(β * (ε - μ) * n))) / (∑' n : ℕ, Real.exp (-(β * (ε - μ) * n)))
      = 1 / (Real.exp (β * (ε - μ)) - 1) :=
  mean_occupation _ (mul_pos hβ (by linarith))

theorem grand_fermi_occupation (x : ℝ) :
    (∑ n ∈ Finset.range 2, (n : ℝ) * Real.exp (-(x * n))) / (∑ n ∈ Finset.range 2, Real.exp (-(x * n)))
      = 1 / (Real.exp x + 1) := by
  have hpos := Real.exp_pos x
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, mul_zero, neg_zero,
    Real.exp_zero, zero_mul, zero_add, mul_one, one_mul]
  rw [Real.exp_neg]; field_simp

theorem grand_bose_all_modes {κ : Type*} [Fintype κ] [Nonempty κ] (β μ : ℝ) (ε : κ → ℝ) (hβ : 0 < β) :
    (∀ k, Summable fun n : ℕ => Real.exp (-(β * (ε k - μ) * n))) ↔ μ < Finset.univ.inf' Finset.univ_nonempty ε := by
  simp only [grand_mode_summable_iff β _ μ hβ, Finset.lt_inf'_iff, Finset.mem_univ, true_implies]

theorem grand_log_deriv {ι : Type*} [Fintype ι] [Nonempty ι] (E N : ι → ℝ) (β μ : ℝ) :
    HasDerivAt (fun m : ℝ => Real.log (∑ i, Real.exp (-(β * (E i - m * N i)))))
      (β * ((∑ i, N i * Real.exp (-(β * (E i - μ * N i)))) / ∑ i, Real.exp (-(β * (E i - μ * N i))))) μ := by
  have hz : 0 < ∑ i, Real.exp (-(β * (E i - μ * N i))) := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hd : HasDerivAt (fun m : ℝ => ∑ i, Real.exp (-(β * (E i - m * N i))))
      (∑ i, Real.exp (-(β * (E i - μ * N i))) * (β * N i)) μ := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun m : ℝ => -(β * (E i - m * N i))) (β * N i) μ := by
      have h0 : HasDerivAt (fun m : ℝ => (β * N i) * m + -(β * E i)) (β * N i) μ := by
        simpa using ((hasDerivAt_id μ).const_mul (β * N i)).add_const (-(β * E i))
      have e : (fun m : ℝ => -(β * (E i - m * N i))) = fun m : ℝ => (β * N i) * m + -(β * E i) := by funext m; ring
      rw [e]; exact h0
    exact h1.exp
  have := hd.log hz.ne'
  convert this using 1
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem reduced_kernel_grand_balance {ι ρ : Type*} [Fintype ρ]
    (T : ι × ρ → ι × ρ → ℝ) (E N : ι → ℝ) (ε n : ρ → ℝ) (β μ : ℝ)
    (hsym : ∀ x y, T x y = T y x)
    (hE : ∀ x y, T x y ≠ 0 → E x.1 + ε x.2 = E y.1 + ε y.2)
    (hN : ∀ x y, T x y ≠ 0 → N x.1 + n x.2 = N y.1 + n y.2) (i j : ι) :
    (∑ r, ∑ s, T (i, s) (j, r) * Real.exp (-(β * (ε r - μ * n r)))) * Real.exp (-(β * (E j - μ * N j)))
      = (∑ r, ∑ s, T (j, s) (i, r) * Real.exp (-(β * (ε r - μ * n r)))) * Real.exp (-(β * (E i - μ * N i))) :=
  reduced_kernel_detailed_balance T (fun a => E a - μ * N a) (fun r => ε r - μ * n r) β hsym
    (fun x y h => by have h1 := hE x y h; have h2 := hN x y h; linear_combination h1 - μ * h2) i j

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics
