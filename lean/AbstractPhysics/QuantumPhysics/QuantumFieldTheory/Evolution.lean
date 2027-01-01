import Mathlib

/-!
# Evolution

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Filter Topology

/-- §9.6: if the evolution of a sum factorizes into the two evolutions for all times, the two
terms commute. -/
theorem factorization_forces_commuting {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (a b : A)
    (h : ∀ t : ℝ, NormedSpace.exp (t • (a + b)) = NormedSpace.exp (t • a) * NormedSpace.exp (t • b)) :
    a * b = b * a := by
  have e (x : A) (t : ℝ) := hasDerivAt_exp_smul_const (𝕂 := ℝ) x t
  have e' (x : A) (t : ℝ) := hasDerivAt_exp_smul_const' (𝕂 := ℝ) x t
  have L1 : ∀ t : ℝ, (a + b) * NormedSpace.exp (t • (a+b)) =
      a * (NormedSpace.exp (t • a) * NormedSpace.exp (t • b)) + NormedSpace.exp (t • a) * (b * NormedSpace.exp (t • b)) := by
    intro t
    have h1 := e' (a+b) t
    have h2 := (e' a t).mul (e' b t)
    have h3 : (fun t : ℝ => NormedSpace.exp (t • (a+b))) = (fun t : ℝ => NormedSpace.exp (t • a)) * (fun t : ℝ => NormedSpace.exp (t • b)) := by
      funext t; exact h t
    rw [h3] at h1
    simpa [mul_assoc] using h1.unique h2
  have L2 : ∀ t : ℝ, b * NormedSpace.exp (t • a) * NormedSpace.exp (t • b) = NormedSpace.exp (t • a) * b * NormedSpace.exp (t • b) := by
    intro t; have := L1 t; rw [h t, add_mul] at this
    simpa [mul_assoc] using add_left_cancel this
  have d1 := ((e' a 0).const_mul b).mul (e' b 0)
  have d2 := ((e' a 0).mul_const b).mul (e' b 0)
  have h3 : ((fun t : ℝ => b * NormedSpace.exp (t • a)) * fun t : ℝ => NormedSpace.exp (t • b)) = ((fun t : ℝ => NormedSpace.exp (t • a) * b) * fun t : ℝ => NormedSpace.exp (t • b)) := by
    funext t; exact L2 t
  rw [h3] at d1
  have := d1.unique d2
  simpa using this.symm

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Filter Topology

/-- one-parameter groups U, V in any group whose product is again a one-parameter group commute at all times -/
theorem product_group_forces_commuting {G : Type*} [Group G] (U V W : ℝ → G)
    (hU : ∀ s t, U (s + t) = U s * U t) (hV : ∀ s t, V (s + t) = V s * V t)
    (hW : ∀ s t, W (s + t) = W s * W t) (h : ∀ t, W t = U t * V t) (s t : ℝ) :
    U t * V s = V s * U t := by
  have e := hW s t
  rw [h, h, h, hU, hV] at e
  have e1 : U s * (U t * V s) * V t = U s * (V s * U t) * V t := by simpa [mul_assoc] using e
  exact mul_left_cancel (mul_right_cancel e1)

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Finset

open scoped ENNReal

/-- 10.7: the binned phase against the exact one -/
theorem binned_phase_error (t ħ E e m : ℝ) (hħ : 0 < ħ) (h : |E - e| ≤ m) :
    ‖Complex.exp (Complex.I * (-(t*e/ħ) : ℝ)) - Complex.exp (Complex.I * (-(t*E/ħ) : ℝ))‖ ≤ |t| * m / ħ := by
  have k := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(t*e/ħ) + t*E/ħ)
  have e1 : Complex.exp (Complex.I * (-(t*e/ħ) : ℝ)) - Complex.exp (Complex.I * (-(t*E/ħ) : ℝ))
     = Complex.exp (Complex.I * (-(t*E/ħ) : ℝ)) * (Complex.exp (Complex.I * ((-(t*e/ħ) + t*E/ħ : ℝ))) - 1) := by
    rw [mul_sub, ← Complex.exp_add]; congr 2 <;> [(push_cast; ring_nf); simp]
  have n1 : ‖Complex.exp (Complex.I * (-(t*E/ħ) : ℝ))‖ = 1 := by rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
  rw [e1, norm_mul, n1, one_mul]
  refine k.trans ?_
  rw [show -(t*e/ħ) + t*E/ħ = t * (E - e) / ħ by ring, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hħ]
  gcongr

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
