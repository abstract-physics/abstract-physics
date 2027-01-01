import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Determinant of lift

Node of the theory: `AbstractStructure.Dynamics`.
-/

namespace AbstractPhysics.AbstractStructure.Dynamics

section

open Matrix Finset Equiv

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- For matrices `M`, `M'`: `Σ_σ ε(σ) Σ_j M'(σ j, j) ∏_{i ≠ j} M(σ i, i) = tr (adj M · M')`. -/
theorem det_leibniz_sum (M M' : Matrix n n R) :
    ∑ σ : Perm n, ((Perm.sign σ : ℤ) : R) * ∑ j, M' (σ j) j * ∏ i ∈ univ.erase j, M (σ i) i
      = trace (adjugate M * M') := by
  have h : ∀ j, (adjugate M * M') j j = (M.updateCol j (fun k => M' k j)).det := by
    intro j
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  rw [trace]
  simp only [diag_apply, h, det_apply']
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ j), updateCol_self]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [updateCol_ne (ne_of_mem_erase hi)]

/-- The Leibniz rule for a finite product. -/
theorem prod_leibniz (D : R →+ R) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) :
    D (∏ i ∈ s, f i) = ∑ j ∈ s, D (f j) * ∏ i ∈ s.erase j, f i := by
  have hD1 : D 1 = 0 := by
    have := hD 1 1
    simp only [mul_one, one_mul] at this
    exact left_eq_add.mp this |> fun h => by simpa using h
  induction s using Finset.induction_on with
  | empty => simp [hD1]
  | insert a s ha ih =>
    rw [prod_insert ha, hD, ih, sum_insert ha, erase_insert ha, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hne : a ≠ j := fun h => ha (h ▸ hj)
    rw [erase_insert_of_ne hne, prod_insert (fun h => ha (mem_of_mem_erase h))]
    ring

/-- M3-T017. Jacobi's formula for a derivation of a commutative ring, applied entrywise:
`D (det M) = tr (adj M · D M)`. -/
theorem derivation_det (D : R →+ R) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (M : Matrix n n R) : D M.det = trace (adjugate M * M.map D) := by
  have hD1 : D 1 = 0 := by
    have := hD 1 1
    simp only [mul_one, one_mul] at this
    simpa using this
  have hsign : ∀ σ : Perm n, D (((Perm.sign σ : ℤ) : R)) = 0 := by
    intro σ
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, hD1]
  rw [← det_leibniz_sum, det_apply', map_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [hD, hsign, zero_mul, zero_add, prod_leibniz D hD]
  rfl

/-- M3-T017. If `D G = B G` entrywise, then `D (det G) = tr B · det G`. -/
theorem det_of_first_order (D : R →+ R) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (G B : Matrix n n R) (h : G.map D = B * G) : D G.det = trace B * G.det := by
  rw [derivation_det D hD, h, ← Matrix.mul_assoc, trace_mul_cycle, mul_adjugate,
    Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, mul_comm]

/-- Jacobi's formula for a matrix of real functions. -/
theorem hasDerivAt_det (G : ℝ → Matrix n n ℝ) (G' : Matrix n n ℝ) (t : ℝ)
    (h : ∀ i j, HasDerivAt (fun s => G s i j) (G' i j) t) :
    HasDerivAt (fun s => (G s).det) (trace (adjugate (G t) * G')) t := by
  rw [← det_leibniz_sum]
  simp only [det_apply']
  refine HasDerivAt.fun_sum fun σ _ => ?_
  have hp := HasDerivAt.finsetProd (u := univ) (f := fun i s => G s (σ i) i)
    (f' := fun i => G' (σ i) i) (x := t) (fun i _ => h (σ i) i)
  have := hp.const_mul (((Perm.sign σ : ℤ) : ℝ))
  convert this using 1
  · funext s; simp [Finset.prod_apply]
  · congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mul_comm]

/-- M3-T013. Liouville's formula: if `G' = B G` on the line and `T' = tr B`, then
`det G(t) = det G(t₀) · exp (T(t) − T(t₀))`. -/
theorem liouville_formula (G B : ℝ → Matrix n n ℝ)
    (hG : ∀ t i j, HasDerivAt (fun s => G s i j) ((B t * G t) i j) t)
    (T : ℝ → ℝ) (hT : ∀ t, HasDerivAt T (trace (B t)) t) (t t₀ : ℝ) :
    (G t).det = (G t₀).det * Real.exp (T t - T t₀) := by
  have hdet : ∀ s, HasDerivAt (fun u => (G u).det) (trace (B s) * (G s).det) s := by
    intro s
    have := hasDerivAt_det G (B s * G s) s (hG s)
    rwa [← Matrix.mul_assoc, trace_mul_cycle, mul_adjugate, Matrix.smul_mul, Matrix.one_mul,
      trace_smul, smul_eq_mul, mul_comm] at this
  let f : ℝ → ℝ := fun s => (G s).det * Real.exp (-T s)
  have hf : ∀ s, HasDerivAt f 0 s := by
    intro s
    have h1 := (hdet s).mul (((hT s).neg).exp)
    convert h1 using 1
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t t₀
  simp only [f] at hconst
  have e : (G t).det = (G t).det * Real.exp (-T t) * Real.exp (T t) := by
    rw [mul_assoc, ← Real.exp_add]; simp
  rw [e, hconst, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- M3-T013. Hence a lift that is invertible at one point is invertible everywhere. -/
theorem liouville_det_ne_zero (G B : ℝ → Matrix n n ℝ)
    (hG : ∀ t i j, HasDerivAt (fun s => G s i j) ((B t * G t) i j) t)
    (T : ℝ → ℝ) (hT : ∀ t, HasDerivAt T (trace (B t)) t) (t t₀ : ℝ)
    (h₀ : (G t₀).det ≠ 0) : (G t).det ≠ 0 := by
  rw [liouville_formula G B hG T hT t t₀]
  exact mul_ne_zero h₀ (Real.exp_pos _).ne'

end

end AbstractPhysics.AbstractStructure.Dynamics
