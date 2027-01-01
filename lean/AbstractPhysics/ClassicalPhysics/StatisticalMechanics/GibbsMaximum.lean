import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Gibbs maximum

Node of the theory: `ClassicalPhysics.StatisticalMechanics`.
-/

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset

variable {ι : Type*}

theorem cross_entropy_eq (s : Finset ι) (p q E : ι → ℝ) (β lnZ : ℝ)
    (hG : ∀ i ∈ s, Real.log (p i) = -β * E i - lnZ) (hp1 : ∑ i ∈ s, p i = 1)
    (hq1 : ∑ i ∈ s, q i = 1) (hE : ∑ i ∈ s, q i * E i = ∑ i ∈ s, p i * E i) :
    -∑ i ∈ s, q i * Real.log (p i) = -∑ i ∈ s, p i * Real.log (p i) := by
  have e : ∀ w : ι → ℝ, ∑ i ∈ s, w i * Real.log (p i)
      = -β * ∑ i ∈ s, w i * E i - lnZ * ∑ i ∈ s, w i := by
    intro w
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi; rw [hG i hi]; ring
  rw [e q, e p, hE, hp1, hq1]

theorem gibbs_maximizes_entropy (s : Finset ι) (p q E : ι → ℝ) (β lnZ : ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hG : ∀ i ∈ s, Real.log (p i) = -β * E i - lnZ) (hp1 : ∑ i ∈ s, p i = 1)
    (hq1 : ∑ i ∈ s, q i = 1) (hE : ∑ i ∈ s, q i * E i = ∑ i ∈ s, p i * E i) :
    -∑ i ∈ s, q i * Real.log (q i) ≤ -∑ i ∈ s, p i * Real.log (p i) := by
  rw [← cross_entropy_eq s p q E β lnZ hG hp1 hq1 hE]
  have h : ∑ i ∈ s, q i * (Real.log (p i) - Real.log (q i)) ≤ ∑ i ∈ s, (p i - q i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hqi := hq i hi; have hpi := hp i hi
    have h1 : Real.log (p i / q i) ≤ p i / q i - 1 := Real.log_le_sub_one_of_pos (div_pos hpi hqi)
    rw [Real.log_div hpi.ne' hqi.ne'] at h1
    calc q i * (Real.log (p i) - Real.log (q i)) ≤ q i * (p i / q i - 1) :=
          mul_le_mul_of_nonneg_left h1 hqi.le
      _ = p i - q i := by field_simp
  have h0 : ∑ i ∈ s, (p i - q i) = 0 := by rw [Finset.sum_sub_distrib, hp1, hq1]; ring
  have h2 : ∑ i ∈ s, q i * (Real.log (p i) - Real.log (q i))
      = ∑ i ∈ s, q i * Real.log (p i) - ∑ i ∈ s, q i * Real.log (q i) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  linarith

theorem gibbs_maximizer_unique (s : Finset ι) (p q E : ι → ℝ) (β lnZ : ℝ)
    (hp : ∀ i ∈ s, 0 < p i) (hq : ∀ i ∈ s, 0 < q i)
    (hG : ∀ i ∈ s, Real.log (p i) = -β * E i - lnZ) (hp1 : ∑ i ∈ s, p i = 1)
    (hq1 : ∑ i ∈ s, q i = 1) (hE : ∑ i ∈ s, q i * E i = ∑ i ∈ s, p i * E i)
    (hne : ∃ i ∈ s, q i ≠ p i) :
    -∑ i ∈ s, q i * Real.log (q i) < -∑ i ∈ s, p i * Real.log (p i) := by
  rw [← cross_entropy_eq s p q E β lnZ hG hp1 hq1 hE]
  have hterm : ∀ i ∈ s, q i * (Real.log (p i) - Real.log (q i)) ≤ p i - q i := by
    intro i hi
    have hqi := hq i hi; have hpi := hp i hi
    have h1 : Real.log (p i / q i) ≤ p i / q i - 1 := Real.log_le_sub_one_of_pos (div_pos hpi hqi)
    rw [Real.log_div hpi.ne' hqi.ne'] at h1
    calc q i * (Real.log (p i) - Real.log (q i)) ≤ q i * (p i / q i - 1) :=
          mul_le_mul_of_nonneg_left h1 hqi.le
      _ = p i - q i := by field_simp
  obtain ⟨j, hj, hjne⟩ := hne
  have hstrict : q j * (Real.log (p j) - Real.log (q j)) < p j - q j := by
    have hqj := hq j hj; have hpj := hp j hj
    have hx : p j / q j ≠ 1 := by
      intro h; apply hjne; field_simp at h; linarith
    have h1 : Real.log (p j / q j) < p j / q j - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hpj hqj) hx
    rw [Real.log_div hpj.ne' hqj.ne'] at h1
    calc q j * (Real.log (p j) - Real.log (q j)) < q j * (p j / q j - 1) :=
          mul_lt_mul_of_pos_left h1 hqj
      _ = p j - q j := by field_simp
  have h : ∑ i ∈ s, q i * (Real.log (p i) - Real.log (q i)) < ∑ i ∈ s, (p i - q i) :=
    Finset.sum_lt_sum hterm ⟨j, hj, hstrict⟩
  have h0 : ∑ i ∈ s, (p i - q i) = 0 := by rw [Finset.sum_sub_distrib, hp1, hq1]; ring
  have h2 : ∑ i ∈ s, q i * (Real.log (p i) - Real.log (q i))
      = ∑ i ∈ s, q i * Real.log (p i) - ∑ i ∈ s, q i * Real.log (q i) := by
    rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; ring
  linarith

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics
