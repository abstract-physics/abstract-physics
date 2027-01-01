import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Free generation

Node of the theory: `AbstractStructure.Statistics`.
-/

namespace AbstractPhysics.AbstractStructure.Statistics

section

open Finset

/-- M4-T022. Free generation with finitely many generators. -/
theorem free_generation (n : ℕ) : ∀ (r : Fin n → ℝ), (∀ a, 0 ≤ r a) → (∀ a, r a < 1) →
    HasSum (fun k : Fin n → ℕ => ∏ a, r a ^ k a) (∏ a, (1 - r a)⁻¹) := by
  induction n with
  | zero =>
    intro r _ _
    have h := hasSum_unique (fun _ : Fin 0 → ℕ => (1 : ℝ))
    convert h using 1
    · funext k; simp
    · simp
  | succ n ihn =>
    intro r h0 h1
    have ih := ihn (fun a => r a.succ) (fun a => h0 _) (fun a => h1 _)
    have g := hasSum_geometric_of_lt_one (h0 0) (h1 0)
    have hf0 : (0 : ℕ → ℝ) ≤ fun k => r 0 ^ k := fun k => pow_nonneg (h0 0) k
    have hg0 : (0 : (Fin n → ℕ) → ℝ) ≤ fun k => ∏ a, r a.succ ^ k a :=
      fun k => prod_nonneg fun a _ => pow_nonneg (h0 _) _
    have hs := Summable.mul_of_nonneg (f := fun k => r 0 ^ k)
      (g := fun k : Fin n → ℕ => ∏ a, r a.succ ^ k a) g.summable ih.summable hf0 hg0
    have hm := g.mul ih hs
    have := (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).symm.hasSum_iff.mpr hm
    rw [Fin.prod_univ_succ]
    convert this using 1
    funext k
    exact Fin.prod_univ_succ (fun a => r a ^ k a)

/-- M4-T022. Free generation with an additive weight: for `s > 0` and weights `ℓ(a) > 0`,
`Σ_n e^{−s ℓ(n)} = ∏_a (1 − e^{−s ℓ(a)})⁻¹`, where `ℓ(n) = Σ_a n_a ℓ(a)`. -/
theorem free_generation_exp (n : ℕ) (ℓ : Fin n → ℝ) (hℓ : ∀ a, 0 < ℓ a) (s : ℝ) (hs : 0 < s) :
    HasSum (fun k : Fin n → ℕ => Real.exp (-s * ∑ a, (k a : ℝ) * ℓ a))
      (∏ a, (1 - Real.exp (-s * ℓ a))⁻¹) := by
  have h := free_generation n (fun a => Real.exp (-s * ℓ a)) (fun a => (Real.exp_pos _).le)
    (fun a => by
      have h1 : -s * ℓ a < 0 := by have := mul_pos hs (hℓ a); linarith
      have := Real.exp_lt_exp.mpr h1
      simpa using this)
  convert h using 1
  ext k
  rw [mul_sum, Real.exp_sum]
  refine prod_congr rfl fun a _ => ?_
  rw [← Real.exp_natCast_mul]; congr 1; ring

/-- M4-T022. Occupations restricted to `0, 1`: the sum over subsets is `∏ (1 + r_a)`. -/
theorem restricted_generation {ι : Type*} (t : Finset ι) (r : ι → ℝ) :
    ∑ u ∈ t.powerset, ∏ a ∈ u, r a = ∏ a ∈ t, (1 + r a) := by
  classical
  exact (prod_one_add t).symm

/-- M4-T023. `1 + r = (1 − r²)/(1 − r)`: the restricted factor is the quotient of the free
factors at `s` and `2s`. -/
theorem restricted_eq_quotient (r : ℝ) (hr : r ≠ 1) : 1 + r = (1 - r)⁻¹ / (1 - r ^ 2)⁻¹ := by
  have : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
  field_simp; ring

/-- M4-T023. Mean occupation of one mode with arbitrary multiplicity: with probabilities
`(1 − r) rⁿ`, the mean is `r/(1 − r)`. -/
theorem geometric_mean (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => (n : ℝ) * ((1 - r) * r ^ n)) (r / (1 - r)) := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_of_nonneg h0]; exact h1
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (1 - r)
  have hne : 1 - r ≠ 0 := by linarith
  convert h using 1
  · ext n; ring
  · field_simp

/-- M4-T023. Second moment of the occupation: `Σ n² (1 − r) rⁿ = r(1 + r)/(1 − r)²`. -/
theorem geometric_second_moment (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) :
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * ((1 - r) * r ^ n)) (r * (1 + r) / (1 - r) ^ 2) := by
  have hr : ‖r‖ < 1 := by rw [Real.norm_of_nonneg h0]; exact h1
  have hne : 1 - r ≠ 0 := by linarith
  have a2 := hasSum_choose_mul_geometric_of_norm_lt_one 2 hr
  have a1 := hasSum_choose_mul_geometric_of_norm_lt_one 1 hr
  have a0 := hasSum_geometric_of_lt_one h0 h1
  have h := (((a2.mul_left 2).sub (a1.mul_left 3)).add a0).mul_left (1 - r)
  convert h using 1
  · ext n
    have c2 : ((n + 2).choose 2 : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 := by
      rw [Nat.cast_choose_two]; push_cast; ring
    have c1 : ((n + 1).choose 1 : ℝ) = (n : ℝ) + 1 := by simp
    rw [c2, c1]; ring
  · field_simp; ring

/-- M4-T023. Variance of the occupation of one mode with arbitrary multiplicity:
`⟨N²⟩ − ⟨N⟩² = ⟨N⟩ (1 + ⟨N⟩)` with `⟨N⟩ = r/(1 − r)`. -/
theorem geometric_variance (r : ℝ) (h1 : r ≠ 1) :
    r * (1 + r) / (1 - r) ^ 2 - (r / (1 - r)) ^ 2 = r / (1 - r) * (1 + r / (1 - r)) := by
  have : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp; ring

/-- M4-T023. With `r = e^{−x}`: `r/(1 − r) = 1/(eˣ − 1)` and `r/(1 + r) = 1/(eˣ + 1)`. -/
theorem occupation_exp (x : ℝ) (hx : x ≠ 0) :
    Real.exp (-x) / (1 - Real.exp (-x)) = 1 / (Real.exp x - 1) ∧
    Real.exp (-x) / (1 + Real.exp (-x)) = 1 / (Real.exp x + 1) := by
  have hp := Real.exp_pos x
  have h1 : Real.exp x - 1 ≠ 0 := by
    intro h
    exact hx (by simpa using (Real.exp_eq_one_iff x).mp (by linarith))
  rw [Real.exp_neg]
  constructor <;> field_simp

/-- M4-T023. Occupation `0, 1` with weights `1, r`: mean `p = r/(1 + r)` and variance
`p (1 − p)`. -/
theorem bernoulli_variance (r : ℝ) (hr : 1 + r ≠ 0) :
    (0 ^ 2 * 1 + 1 ^ 2 * r) / (1 + r) - ((0 * 1 + 1 * r) / (1 + r)) ^ 2
      = r / (1 + r) * (1 - r / (1 + r)) := by
  field_simp; ring

end

end AbstractPhysics.AbstractStructure.Statistics
