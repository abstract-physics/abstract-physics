import Mathlib

/-!
# Counting force

Node of the theory: `Unification.GeometricStatisticalCorrespondence`.
-/

namespace AbstractPhysics.Unification.GeometricStatisticalCorrespondence

section

open Finset

theorem counting_force {ι : Type*} [Fintype ι] [Nonempty ι] (ε : ι → ℝ) (β N : ℝ) :
    HasDerivAt (fun s : ℝ => Real.log (∑ i, Real.exp (-(β * s * ε i))))
      (-β * ((∑ i, ε i * Real.exp (-(β * N * ε i))) / ∑ i, Real.exp (-(β * N * ε i)))) N := by
  have hz : 0 < ∑ i, Real.exp (-(β * N * ε i)) := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hd : HasDerivAt (fun s : ℝ => ∑ i, Real.exp (-(β * s * ε i)))
      (∑ i, Real.exp (-(β * N * ε i)) * (-(β * ε i))) N := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => -(β * s * ε i)) (-(β * ε i)) N := by
      have h0 : HasDerivAt (fun s : ℝ => (-(β * ε i)) * s) (-(β * ε i)) N := by
        simpa using (hasDerivAt_id N).const_mul (-(β * ε i))
      have e : (fun s : ℝ => -(β * s * ε i)) = fun s : ℝ => (-(β * ε i)) * s := by funext s; ring
      rw [e]; exact h0
    exact h1.exp
  have := hd.log hz.ne'
  convert this using 1
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end

end AbstractPhysics.Unification.GeometricStatisticalCorrespondence
