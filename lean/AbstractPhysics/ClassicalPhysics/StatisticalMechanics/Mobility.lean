import Mathlib

/-!
# Mobility

Node of the theory: `ClassicalPhysics.StatisticalMechanics`.
-/

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

theorem tilted_rates_detailed_balance (k β F s : ℝ) (hk : 0 < k) :
    Real.log (k * Real.exp (β * F * s / 2)) - Real.log (k * Real.exp (-(β * F * s / 2))) = β * F * s := by
  rw [Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_mul hk.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

theorem drift_current (k β F s n : ℝ) :
    (k * Real.exp (β * F * s / 2) - k * Real.exp (-(β * F * s / 2))) * n = 2 * k * n * Real.sinh (β * F * s / 2) := by
  rw [Real.sinh_eq]; ring

theorem mobility_at_zero_force (k β s n : ℝ) :
    HasDerivAt (fun F : ℝ => 2 * k * n * Real.sinh (β * F * s / 2)) (k * β * s * n) 0 := by
  have h1 : HasDerivAt (fun F : ℝ => β * F * s / 2) (β * s / 2) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).const_mul β).mul_const s).div_const 2
    simpa using this
  have h2 := (h1.sinh).const_mul (2 * k * n)
  convert h2 using 1
  simp; ring

theorem no_current_at_tilted_occupations (k β F s n : ℝ) :
    k * Real.exp (β * F * s / 2) * n - k * Real.exp (-(β * F * s / 2)) * (n * Real.exp (β * F * s)) = 0 := by
  have : Real.exp (-(β * F * s / 2)) * Real.exp (β * F * s) = Real.exp (β * F * s / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc k * Real.exp (β * F * s / 2) * n - k * Real.exp (-(β * F * s / 2)) * (n * Real.exp (β * F * s))
      = k * n * (Real.exp (β * F * s / 2) - Real.exp (-(β * F * s / 2)) * Real.exp (β * F * s)) := by ring
    _ = 0 := by rw [this]; ring

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Filter Topology

/-- A: any rates in detailed balance, `kl` only continuous at no force, `kl 0 = k`. -/
theorem mobility_general_split (kr kl : ℝ → ℝ) (k β s n : ℝ)
    (hdb : ∀ F, kr F = kl F * Real.exp (β * F * s))
    (hc : ContinuousAt kl 0) (h0 : kl 0 = k) :
    HasDerivAt (fun F => (kr F - kl F) * n) (k * β * s * n) 0 := by
  have he : HasDerivAt (fun F : ℝ => Real.exp (β * F * s) - 1) (β * s) 0 := by
    have h1 : HasDerivAt (fun F : ℝ => β * F * s) (β * s) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul β).mul_const s
    simpa using h1.exp.sub_const 1
  have key : HasDerivAt (fun F => kl F * (Real.exp (β * F * s) - 1)) (k * (β * s)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope] at he ⊢
    have := (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).mul he
    rw [h0] at this
    refine this.congr fun F => ?_
    simp [slope_def_field]; ring
  have h2 := key.mul_const n
  convert h2 using 1
  · funext F; rw [hdb F]; ring
  · ring

/-- B: rate of place per carrier, `s (kr - kl)`; its derivative is `β D`, `D = k s²`. -/
theorem mobility_eq_beta_D (kr kl : ℝ → ℝ) (k β s D : ℝ) (hD : D = k * s ^ 2)
    (hdb : ∀ F, kr F = kl F * Real.exp (β * F * s))
    (hc : ContinuousAt kl 0) (h0 : kl 0 = k) :
    HasDerivAt (fun F => s * (kr F - kl F)) (β * D) 0 := by
  have h := mobility_general_split kr kl k β s s hdb hc h0
  convert h using 1
  · funext F; ring
  · rw [hD]; ring

/-- C: with detailed balance and positive rates, no current exactly at the Gibbs ratio, any split. -/
theorem no_current_iff (kr kl β F s a b : ℝ) (hl : 0 < kl)
    (hdb : kr = kl * Real.exp (β * F * s)) :
    kr * a - kl * b = 0 ↔ b = a * Real.exp (β * F * s) := by
  subst hdb
  constructor
  · intro h
    have : kl * (a * Real.exp (β * F * s) - b) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hl.ne'
    · linarith
  · rintro rfl; ring

/-- D: rate of the mean place of a finite distribution on the line, from the equation of the means. -/
theorem mean_place_rate (kr kl s : ℝ) (p : ℤ →₀ ℝ) :
    (p.sum fun j v => kr * v * (s * ((j + 1 : ℤ) : ℝ) - s * j) + kl * v * (s * ((j - 1 : ℤ) : ℝ) - s * j))
      = s * (kr - kl) * p.sum fun _ v => v := by
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun j _ => ?_
  push_cast; ring

example (k β s n : ℝ) :
    HasDerivAt (fun F : ℝ => (k * Real.exp (β * F * s) - k) * n) (k * β * s * n) 0 :=
  mobility_general_split (fun F => k * Real.exp (β * F * s)) (fun _ => k) k β s n
    (fun _ => rfl) continuousAt_const rfl

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics
