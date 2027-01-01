import Mathlib

/-!
# Frequencies and continuous labels

Node of the theory: `QuantumPhysics.QuantumMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

section

open Finset

/-- P20.3 for classes of functions: the equation holds almost everywhere only. -/
theorem multiplication_ae (f : ℝ → ℂ) (c : ℂ) (h : ∀ᵐ x : ℝ, (x : ℂ) * f x = c * f x) :
    ∀ᵐ x : ℝ, f x = 0 := by
  have hc : ∀ᵐ x : ℝ, x ≠ c.re := by
    simp [MeasureTheory.ae_iff]
  filter_upwards [h, hc] with x hx hxc
  have h2 : ((x : ℂ) - c) * f x = 0 := by rw [sub_mul, hx, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by rw [← sub_eq_zero.mp h3]; simp) hxc
  · exact h3

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

section

open Finset

theorem frequency_mean_square (N : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * ((N : ℝ) * p - k) ^ 2
      = N * p * (1 - p) := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.variance ℝ N)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_natCast, Polynomial.eval_one, bernsteinPolynomial, nsmul_eq_mul] at h
  rw [← h]; exact Finset.sum_congr rfl fun k _ => by ring

theorem frequency_mean_square_div (N : ℕ) (hN : 0 < N) (p : ℝ) :
    ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * ((k : ℝ) / N - p) ^ 2
      = p * (1 - p) / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h := frequency_mean_square N p
  have e : ∀ k : ℕ, (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * ((k : ℝ) / N - p) ^ 2
      = (1 / (N : ℝ) ^ 2) * ((N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) * ((N : ℝ) * p - k) ^ 2) := by
    intro k; field_simp; ring
  simp_rw [e, ← Finset.mul_sum, h]; field_simp

theorem multiplication_no_eigenfunction (f : ℝ → ℂ) (c : ℂ) (h : ∀ x : ℝ, (x : ℂ) * f x = c * f x) :
    MeasureTheory.volume {x : ℝ | f x ≠ 0} = 0 := by
  apply Set.Subsingleton.measure_zero
  have key : ∀ x : ℝ, f x ≠ 0 → (x : ℂ) = c := by
    intro x hx
    have h2 : ((x : ℂ) - c) * f x = 0 := by rw [sub_mul, h x, sub_self]
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact sub_eq_zero.mp h3
    · exact absurd h3 hx
  intro x hx y hy
  exact Complex.ofReal_injective ((key x hx).trans (key y hy).symm)

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

section

open Finset

/-- P20.1, second half: the weight of the part with a wrong frequency. -/
theorem wrong_frequency_weight (N : ℕ) (hN : 0 < N) (p δ : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (hδ : 0 < δ) :
    ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => δ < |(k : ℝ) / N - p|),
      (N.choose k : ℝ) * p ^ k * (1 - p) ^ (N - k) ≤ p * (1 - p) / (N * δ ^ 2) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hq : 0 ≤ 1 - p := by linarith
  rw [← div_div, le_div_iff₀ (by positivity), ← frequency_mean_square_div N hN p, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum fun k hk => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ => by positivity)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hk2 := (Finset.mem_filter.mp hk).2
  rw [← sq_abs ((k : ℝ) / N - p)]
  exact pow_le_pow_left₀ hδ.le hk2.le 2

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics
