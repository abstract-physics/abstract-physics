import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Free energy minimum

Node of the theory: `QuantumPhysics.QuantumStatisticalMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

section

open Finset

/-- QU-T017. For `p ≥ 0`, `q > 0`: `p (ln p − ln q) ≥ p − q`. -/
theorem log_ratio_ge (p q : ℝ) (hp : 0 ≤ p) (hq : 0 < q) :
    p - q ≤ p * (Real.log p - Real.log q) := by
  rcases hp.eq_or_lt with h0 | hpos
  · rw [← h0]
    simp only [zero_sub, Real.log_zero, mul_neg, zero_mul, neg_zero, Left.neg_nonpos_iff]
    exact hq.le
  · have hl := Real.log_le_sub_one_of_pos (div_pos hq hpos)
    rw [Real.log_div hq.ne' hpos.ne'] at hl
    have := mul_le_mul_of_nonneg_left hl hpos.le
    have e : p * (q / p - 1) = q - p := by field_simp
    rw [e] at this
    linarith

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

section

open Finset

variable {ι κ : Type*}

/-- QU-T017. The inequality of Klein in spectral form. Let `p ≥ 0` and `q > 0` be the
eigenvalues of two states and `w ≥ 0` weights with unit row and column sums. Then
`Σ_a p_a ln p_a − Σ_{a,b} p_a w(a,b) ln q_b ≥ Σ p − Σ q`. -/
theorem klein_spectral (s : Finset ι) (t : Finset κ) (p : ι → ℝ) (q : κ → ℝ) (w : ι → κ → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) (hq : ∀ b ∈ t, 0 < q b) (hw : ∀ a ∈ s, ∀ b ∈ t, 0 ≤ w a b)
    (hrow : ∀ a ∈ s, ∑ b ∈ t, w a b = 1) (hcol : ∀ b ∈ t, ∑ a ∈ s, w a b = 1) :
    ∑ a ∈ s, p a - ∑ b ∈ t, q b
      ≤ ∑ a ∈ s, p a * Real.log (p a) - ∑ a ∈ s, ∑ b ∈ t, p a * w a b * Real.log (q b) := by
  have e1 : ∑ a ∈ s, p a * Real.log (p a) - ∑ a ∈ s, ∑ b ∈ t, p a * w a b * Real.log (q b)
      = ∑ a ∈ s, ∑ b ∈ t, w a b * (p a * (Real.log (p a) - Real.log (q b))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have : p a * Real.log (p a) = ∑ b ∈ t, w a b * (p a * Real.log (p a)) := by
      rw [← Finset.sum_mul, hrow a ha, one_mul]
    rw [this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  have e2 : ∑ a ∈ s, p a - ∑ b ∈ t, q b = ∑ a ∈ s, ∑ b ∈ t, w a b * (p a - q b) := by
    have h1 : ∑ a ∈ s, ∑ b ∈ t, w a b * p a = ∑ a ∈ s, p a :=
      Finset.sum_congr rfl fun a ha => by rw [← Finset.sum_mul, hrow a ha, one_mul]
    have h2 : ∑ a ∈ s, ∑ b ∈ t, w a b * q b = ∑ b ∈ t, q b := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b hb => by rw [← Finset.sum_mul, hcol b hb, one_mul]
    rw [← h1, ← h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
  rw [e1, e2]
  exact Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb =>
    mul_le_mul_of_nonneg_left (log_ratio_ge _ _ (hp a ha) (hq b hb)) (hw a ha b hb)

/-- QU-T017. The equilibrium state minimizes the free energy among all states: for a state
with eigenvalues `p`, a Hamiltonian with eigenvalues `E`, and overlaps `w`,
`Σ_{a,b} p_a w(a,b) E_b + T Σ_a p_a ln p_a ≥ −T ln Z`. -/
theorem gibbs_minimizes_general (s : Finset ι) (t : Finset κ) (p : ι → ℝ) (E : κ → ℝ)
    (w : ι → κ → ℝ) (β T Z : ℝ) (hT0 : 0 ≤ T) (hT : β * T = 1)
    (hZ : Z = ∑ b ∈ t, Real.exp (-β * E b)) (hZ0 : 0 < Z)
    (hp0 : ∀ a ∈ s, 0 ≤ p a) (hp : ∑ a ∈ s, p a = 1) (hw : ∀ a ∈ s, ∀ b ∈ t, 0 ≤ w a b)
    (hrow : ∀ a ∈ s, ∑ b ∈ t, w a b = 1) (hcol : ∀ b ∈ t, ∑ a ∈ s, w a b = 1) :
    -T * Real.log Z ≤ ∑ a ∈ s, ∑ b ∈ t, p a * w a b * E b + T * ∑ a ∈ s, p a * Real.log (p a) := by
  have hk := klein_spectral s t p (fun b => Real.exp (-β * E b) / Z) w hp0
    (fun b _ => div_pos (Real.exp_pos _) hZ0) hw hrow hcol
  have hq : ∑ b ∈ t, Real.exp (-β * E b) / Z = 1 := by
    rw [← Finset.sum_div, ← hZ, div_self hZ0.ne']
  rw [hp, hq, sub_self] at hk
  have hl : ∀ b, Real.log (Real.exp (-β * E b) / Z) = -β * E b - Real.log Z := fun b => by
    rw [Real.log_div (Real.exp_pos _).ne' hZ0.ne', Real.log_exp]
  have e : ∑ a ∈ s, ∑ b ∈ t, p a * w a b * Real.log (Real.exp (-β * E b) / Z)
      = -β * ∑ a ∈ s, ∑ b ∈ t, p a * w a b * E b - Real.log Z := by
    have h1 : ∀ a ∈ s, ∑ b ∈ t, p a * w a b * Real.log (Real.exp (-β * E b) / Z)
        = -β * ∑ b ∈ t, p a * w a b * E b - Real.log Z * p a := by
      intro a ha
      simp only [hl, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun b _ => by ring
      · rw [← Finset.sum_mul, ← Finset.mul_sum, hrow a ha]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp,
      mul_one]
  rw [e] at hk
  have h := mul_nonneg hT0 hk
  have hW : T * (β * ∑ a ∈ s, ∑ b ∈ t, p a * w a b * E b)
      = ∑ a ∈ s, ∑ b ∈ t, p a * w a b * E b := by
    rw [← mul_assoc, mul_comm T β, hT, one_mul]
  have h' : T * (∑ a ∈ s, p a * Real.log (p a)
        - (-β * ∑ a ∈ s, ∑ b ∈ t, p a * w a b * E b - Real.log Z))
      = T * ∑ a ∈ s, p a * Real.log (p a)
        + T * (β * ∑ a ∈ s, ∑ b ∈ t, p a * w a b * E b) + T * Real.log Z := by ring
  rw [h', hW] at h
  linarith

/-- QU-T020. The Beta integral for natural exponents:
`∫₀¹ uᵏ (1−u)ˡ du = k! l! / (k+l+1)!`. -/
theorem beta_integral (k l : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ k * (1 - u) ^ l
      = (k.factorial * l.factorial : ℝ) / ((k + l + 1).factorial : ℝ) := by
  induction l generalizing k with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [integral_pow, Nat.factorial_succ]
    push_cast
    have : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp
    ring
  | succ l ih =>
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 1)
      (u := fun x : ℝ => (1 - x) ^ (l + 1)) (v := fun x : ℝ => x ^ (k + 1) / (k + 1))
      (u' := fun x : ℝ => -((l + 1 : ℕ) : ℝ) * (1 - x) ^ l) (v' := fun x : ℝ => x ^ k)
      (fun x _ => by
        have h := ((hasDerivAt_id x).const_sub 1).pow (l + 1)
        have e : (-((l + 1 : ℕ) : ℝ) * (1 - x) ^ l)
            = ((l + 1 : ℕ) : ℝ) * (1 - id x) ^ (l + 1 - 1) * -1 := by
          simp only [Nat.add_sub_cancel, id]; ring
        rw [e]; exact h)
      (fun x _ => by
        have h := (hasDerivAt_pow (k + 1) x).div_const ((k : ℝ) + 1)
        have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
        simpa [hk] using h)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have e1 : ∫ u in (0 : ℝ)..1, u ^ k * (1 - u) ^ (l + 1)
        = ∫ x in (0 : ℝ)..1, (1 - x) ^ (l + 1) * x ^ k :=
      intervalIntegral.integral_congr fun x _ => by ring
    have e2 : ∫ x in (0 : ℝ)..1, -((l + 1 : ℕ) : ℝ) * (1 - x) ^ l * (x ^ (k + 1) / (k + 1))
        = -(((l + 1 : ℕ) : ℝ) / (k + 1)) * ∫ x in (0 : ℝ)..1, x ^ (k + 1) * (1 - x) ^ l := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by field_simp
    rw [e1, hparts, e2, ih (k + 1)]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero l), zero_mul, sub_zero, one_pow,
      zero_pow (Nat.succ_ne_zero k), zero_div, mul_zero]
    have hf : ((k + 1 + l + 1).factorial : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have hf' : ((k + (l + 1) + 1).factorial : ℝ) = ((k + 1 + l + 1).factorial : ℝ) := by
      congr 2; ring
    rw [hf', Nat.factorial_succ k, Nat.factorial_succ l]
    push_cast
    field_simp
    ring

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

section

open Finset

variable {ι κ : Type*}

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- QU-T017. The rows of the weights `|W_ab|²` of a unitary matrix sum to one. -/
theorem unitary_row_sum (W : Matrix n n ℂ) (h : W * Wᴴ = 1) (a : n) :
    ∑ b, Complex.normSq (W a b) = 1 := by
  have h1 := congrFun (congrFun h a) a
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at h1
  have e : ∀ b, W a b * star (W a b) = ((Complex.normSq (W a b) : ℝ) : ℂ) := fun b => by
    rw [RCLike.star_def, Complex.mul_conj]
  simp only [e] at h1
  exact_mod_cast h1

/-- QU-T017. The columns sum to one. -/
theorem unitary_col_sum (W : Matrix n n ℂ) (h : Wᴴ * W = 1) (b : n) :
    ∑ a, Complex.normSq (W a b) = 1 := by
  have h1 := congrFun (congrFun h b) b
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply_eq] at h1
  have e : ∀ a, star (W a b) * W a b = ((Complex.normSq (W a b) : ℝ) : ℂ) := fun a => by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj]
  simp only [e] at h1
  exact_mod_cast h1

/-- QU-T017. The trace of a product of two diagonal matrices in two bases related by
`W`: `tr(diag(p) W diag(g) W*) = Σ_{a,b} p_a |W_ab|² g_b`. -/
theorem trace_spectral (W : Matrix n n ℂ) (p g : n → ℝ) :
    (diagonal (fun a => (p a : ℂ)) * W * diagonal (fun b => (g b : ℂ)) * Wᴴ).trace
      = ∑ a, ∑ b, (p a : ℂ) * (Complex.normSq (W a b) : ℂ) * (g b : ℂ) := by
  simp only [Matrix.trace, diag_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, conjTranspose_apply, RCLike.star_def]
  have h := Complex.mul_conj (W a b)
  linear_combination ((p a : ℂ) * (g b : ℂ)) * h

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics
