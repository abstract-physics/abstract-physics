import Mathlib

/-!
# Interacting partition

Node of the theory: `QuantumPhysics.QuantumStatisticalMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

section

open Finset

theorem exp_mean_le {κ : Type*} [Fintype κ] (w E : κ → ℝ) (hw : ∀ b, 0 ≤ w b) (h1 : ∑ b, w b = 1) (β : ℝ) :
    Real.exp (-β * ∑ b, w b * E b) ≤ ∑ b, w b * Real.exp (-β * E b) := by
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := w) (p := fun b => -β * E b)
    (fun b _ => hw b) h1 (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  have e : -β * ∑ b, w b * E b = ∑ b, w b * (-β * E b) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
  rw [e]; exact h

theorem diagonal_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ] (w : ι → κ → ℝ) (E : κ → ℝ) (β : ℝ)
    (hw : ∀ a b, 0 ≤ w a b) (hrow : ∀ a, ∑ b, w a b = 1) (hcol : ∀ b, ∑ a, w a b = 1) :
    ∑ a, Real.exp (-β * ∑ b, w a b * E b) ≤ ∑ b, Real.exp (-β * E b) := by
  calc ∑ a, Real.exp (-β * ∑ b, w a b * E b) ≤ ∑ a, ∑ b, w a b * Real.exp (-β * E b) :=
        Finset.sum_le_sum fun a _ => exp_mean_le (w a) E (hw a) (hrow a) β
    _ = ∑ b, Real.exp (-β * E b) := by
        rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hcol, one_mul]

theorem partition_le_of_energy_ge {ι κ : Type*} [Fintype ι] [Fintype κ] (E : ι → ℝ) (E0 : κ → ℝ)
    (w : ι → κ → ℝ) (β : ℝ) (hβ : 0 ≤ β) (hw : ∀ a b, 0 ≤ w a b) (hrow : ∀ a, ∑ b, w a b = 1)
    (hcol : ∀ b, ∑ a, w a b = 1) (hE : ∀ a, ∑ b, w a b * E0 b ≤ E a) :
    ∑ a, Real.exp (-β * E a) ≤ ∑ b, Real.exp (-β * E0 b) := by
  refine le_trans (Finset.sum_le_sum fun a _ => ?_) (diagonal_sum_le w E0 β hw hrow hcol)
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_left (hE a) hβ
  linarith

theorem partition_ge_mean {κ : Type*} [Fintype κ] (E0 V : κ → ℝ) (β Z0 : ℝ)
    (hZ : Z0 = ∑ b, Real.exp (-β * E0 b)) (hZ0 : 0 < Z0) :
    Z0 * Real.exp (-β * ∑ b, Real.exp (-β * E0 b) / Z0 * V b) ≤ ∑ b, Real.exp (-β * (E0 b + V b)) := by
  have h1 : ∑ b, Real.exp (-β * E0 b) / Z0 = 1 := by rw [← Finset.sum_div, ← hZ, div_self hZ0.ne']
  have h := exp_mean_le (fun b => Real.exp (-β * E0 b) / Z0) V
    (fun b => (div_pos (Real.exp_pos _) hZ0).le) h1 β
  calc Z0 * Real.exp (-β * ∑ b, Real.exp (-β * E0 b) / Z0 * V b)
      ≤ Z0 * ∑ b, Real.exp (-β * E0 b) / Z0 * Real.exp (-β * V b) := mul_le_mul_of_nonneg_left h hZ0.le
    _ = ∑ b, Real.exp (-β * (E0 b + V b)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [show -β * (E0 b + V b) = -β * E0 b + -β * V b by ring, Real.exp_add]; field_simp

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

section

open Finset

/-- P19.1: the lower bound for the partition function itself. -/
theorem partition_lower {ι κ : Type*} [Fintype ι] [Fintype κ] (E : ι → ℝ) (E0 V : κ → ℝ) (w : ι → κ → ℝ)
    (β Z0 : ℝ) (hw : ∀ b a, 0 ≤ w a b) (hrow : ∀ a, ∑ b, w a b = 1) (hcol : ∀ b, ∑ a, w a b = 1)
    (hd : ∀ b, E0 b + V b = ∑ a, w a b * E a) (hZ : Z0 = ∑ b, Real.exp (-β * E0 b)) (hZ0 : 0 < Z0) :
    Z0 * Real.exp (-β * ∑ b, Real.exp (-β * E0 b) / Z0 * V b) ≤ ∑ a, Real.exp (-β * E a) := by
  refine le_trans (partition_ge_mean E0 V β Z0 hZ hZ0) ?_
  simp_rw [hd]
  exact diagonal_sum_le (fun b a => w a b) E β hw hcol hrow

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics
