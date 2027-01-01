import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# T1: the phenomenon of gravitation as deformation and as statistics


* `log_partition_rate` — for a finite set of states with energies `H i x`: the derivative of `(1/β) ln Σ exp(−β H i)`
  is minus the weighted mean of the derivatives of the energies.
* `gathering_form` — for `B k² + a > 0`: `1/(2 β n) − c²/(4 (B k² + a)) < 0` iff `B k² < β n c²/2 − a`.
* `two_direction_moment` — a moment with the two directions `±m`: the derivative of `(1/β) ln cosh(β m B)` is
  `m tanh(β m B) B'`.
* `moment_to_stronger_field` — that rate has the sign of `B B'`, whatever the sign of `m ≠ 0`.
-/

namespace SDGTG

theorem log_partition_rate {ι : Type*} [Fintype ι] [Nonempty ι] (β x : ℝ) (hβ : β ≠ 0) (H : ι → ℝ → ℝ) (H' : ι → ℝ)
    (h : ∀ i, HasDerivAt (H i) (H' i) x) :
    HasDerivAt (fun y => 1 / β * Real.log (∑ i, Real.exp (-β * H i y)))
      (-(∑ i, Real.exp (-β * H i x) * H' i) / ∑ i, Real.exp (-β * H i x)) x := by
  have hZ : 0 < ∑ i, Real.exp (-β * H i x) := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have h1 : HasDerivAt (fun y => ∑ i, Real.exp (-β * H i y)) (∑ i, Real.exp (-β * H i x) * (-β * H' i)) x :=
    HasDerivAt.fun_sum fun i _ => ((h i).const_mul (-β)).exp
  have h2 := (h1.log hZ.ne').const_mul (1 / β)
  convert h2 using 1
  have e : ∑ i, Real.exp (-β * H i x) * (-β * H' i) = -β * ∑ i, Real.exp (-β * H i x) * H' i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  field_simp

theorem gathering_form (β n c B k a : ℝ) (hβ : 0 < β) (hn : 0 < n) (h0 : 0 < B * k ^ 2 + a) :
    1 / (2 * β * n) - c ^ 2 / (4 * (B * k ^ 2 + a)) < 0 ↔ B * k ^ 2 < β * n * c ^ 2 / 2 - a := by
  rw [sub_neg, div_lt_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem two_direction_moment (β m x b' : ℝ) (hβ : β ≠ 0) (b : ℝ → ℝ) (hb : HasDerivAt b b' x) :
    HasDerivAt (fun y => 1 / β * Real.log (Real.cosh (β * m * b y)))
      (m * (Real.sinh (β * m * b x) / Real.cosh (β * m * b x)) * b') x := by
  have h1 : HasDerivAt (fun y => Real.cosh (β * m * b y)) (Real.sinh (β * m * b x) * (β * m * b')) x :=
    (hb.const_mul (β * m)).cosh
  have h2 := (h1.log (Real.cosh_pos _).ne').const_mul (1 / β)
  convert h2 using 1
  field_simp

theorem moment_to_stronger_field (β m b b' : ℝ) (hβ : 0 < β) (hm : m ≠ 0) (h : 0 < b * b') :
    0 < m * (Real.sinh (β * m * b) / Real.cosh (β * m * b)) * b' := by
  have hc := Real.cosh_pos (β * m * b)
  have key : 0 < m * Real.sinh (β * m * b) * b' := by
    rcases lt_or_gt_of_ne hm with hm' | hm' <;> rcases lt_trichotomy b 0 with hb | hb | hb
    · have hb' : b' < 0 := by by_contra hh; push_neg at hh; nlinarith
      have hs : 0 < Real.sinh (β * m * b) := Real.sinh_pos_iff.mpr (by
        have := mul_pos_of_neg_of_neg hm' hb; nlinarith)
      exact mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hm' hs) hb'
    · simp [hb] at h
    · have hb' : 0 < b' := by by_contra hh; push_neg at hh; nlinarith
      have hs : Real.sinh (β * m * b) < 0 := Real.sinh_neg_iff.mpr (by
        have := mul_neg_of_neg_of_pos hm' hb; nlinarith)
      exact mul_pos (mul_pos_of_neg_of_neg hm' hs) hb'
    · have hb' : b' < 0 := by by_contra hh; push_neg at hh; nlinarith
      have hs : Real.sinh (β * m * b) < 0 := Real.sinh_neg_iff.mpr (by
        have := mul_neg_of_pos_of_neg hm' hb; nlinarith)
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hm' hs) hb'
    · simp [hb] at h
    · have hb' : 0 < b' := by by_contra hh; push_neg at hh; nlinarith
      have hs : 0 < Real.sinh (β * m * b) := Real.sinh_pos_iff.mpr (by positivity)
      exact mul_pos (mul_pos hm' hs) hb'
  have e : m * (Real.sinh (β * m * b) / Real.cosh (β * m * b)) * b'
      = m * Real.sinh (β * m * b) * b' / Real.cosh (β * m * b) := by ring
  rw [e]
  exact div_pos key hc

end SDGTG
