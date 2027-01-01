import Mathlib
import AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates
import AbstractPhysics.AbstractStructure.QuantumTheory.SpectralEntropy

/-!
# Reservoir inequality

Node of the theory: `QuantumPhysics.QuantumStatisticalMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

open AbstractPhysics.AbstractStructure.QuantumTheory

section

open Matrix Finset

open scoped ComplexOrder

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- weights in an orthonormal basis `W` -/
theorem diag_weights (τ W : Matrix n n ℂ) (hτ : τ.IsHermitian) (hW : W * Wᴴ = 1) :
    ∃ D : n → n → ℝ, (∀ j k, 0 ≤ D j k) ∧ (∀ j, ∑ k, D j k = 1) ∧ (∀ k, ∑ j, D j k = 1)
      ∧ ∀ k, ((Wᴴ * τ * W) k k).re = ∑ j, D j k * hτ.eigenvalues j := by
  set V : Matrix n n ℂ := (hτ.eigenvectorUnitary : Matrix n n ℂ) with hV
  have v1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hτ.eigenvectorUnitary
  have v2 : V * Vᴴ = 1 := mul_eq_one_comm.mp v1
  have w1 : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
  have s2 : τ = V * Matrix.diagonal (fun k => (hτ.eigenvalues k : ℂ)) * Vᴴ := by
    have := hτ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  set A := Wᴴ * V with hA
  have a1 : A * Aᴴ = 1 := by
    rw [hA, conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = Wᴴ * (V * Vᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [v2, Matrix.mul_one, w1]
  have a2 : Aᴴ * A = 1 := mul_eq_one_comm.mp a1
  refine ⟨fun j k => Complex.normSq (A k j), fun _ _ => Complex.normSq_nonneg _, fun j => ?_, fun k => ?_, fun k => ?_⟩
  · have := congrFun (congrFun a2 j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h2 := congrArg Complex.re this
    simpa [Matrix.conjTranspose_apply, Complex.normSq_apply] using h2
  · have := congrFun (congrFun a1 k) k
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h2 := congrArg Complex.re this
    simpa [Matrix.conjTranspose_apply, Complex.normSq_apply] using h2
  · have e : Wᴴ * τ * W = A * Matrix.diagonal (fun k => (hτ.eigenvalues k : ℂ)) * Aᴴ := by
      rw [hA, conjTranspose_mul, conjTranspose_conjTranspose]
      conv_lhs => rw [s2]
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
    simp [Complex.normSq_apply]; ring

/-- Klein's inequality for a positive semidefinite matrix against weights `q ≥ 0` in any orthonormal basis, with the
support condition `q k = 0 → diagonal entry 0`. -/
theorem klein_matrix (τ W : Matrix n n ℂ) (hτ : τ.PosSemidef) (hW : W * Wᴴ = 1) (q : n → ℝ) (hq : ∀ k, 0 ≤ q k)
    (hs : ∑ k, q k = ∑ k, ((Wᴴ * τ * W) k k).re) (h0 : ∀ k, q k = 0 → ((Wᴴ * τ * W) k k).re = 0) :
    AbstractPhysics.AbstractStructure.QuantumTheory.entropy τ ≤ - ∑ k, ((Wᴴ * τ * W) k k).re * Real.log (q k) := by
  obtain ⟨D, d0, d1, d2, d3⟩ := diag_weights τ W hτ.isHermitian hW
  rw [AbstractPhysics.AbstractStructure.QuantumTheory.entropy_eigenvalues τ hτ.isHermitian]
  set p := hτ.isHermitian.eigenvalues with hp
  have p0 : ∀ j, 0 ≤ p j := hτ.eigenvalues_nonneg
  have key : ∀ j k, D j k * (p j * Real.log (q k)) ≤ D j k * (p j * Real.log (p j) + (q k - p j)) := by
    intro j k
    rcases (hq k).eq_or_lt with h | h
    · have z := h0 k h.symm
      rw [d3, Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (d0 j k) (p0 j)] at z
      have z' := z j (Finset.mem_univ j)
      rcases mul_eq_zero.mp z' with a | a
      · simp [a]
      · simp [a, ← h]
    · refine mul_le_mul_of_nonneg_left ?_ (d0 j k)
      rcases (p0 j).eq_or_lt with h' | h'
      · rw [← h']; simpa using h.le
      · have := Real.log_le_sub_one_of_pos (div_pos h h')
        rw [Real.log_div h.ne' h'.ne'] at this
        have h2 := mul_le_mul_of_nonneg_left this h'.le
        have h3 : p j * (q k / p j - 1) = q k - p j := by field_simp
        rw [h3] at h2; linarith
  have tot : ∑ k, ((Wᴴ * τ * W) k k).re = ∑ j, p j := by
    simp_rw [d3]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, d1, one_mul]
  have L : ∑ k, ((Wᴴ * τ * W) k k).re * Real.log (q k) = ∑ j, ∑ k, D j k * (p j * Real.log (q k)) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [d3, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have R : ∑ j, ∑ k, D j k * (p j * Real.log (p j) + (q k - p j)) = ∑ j, p j * Real.log (p j) := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, d1, one_mul]
    rw [Finset.sum_comm (f := fun j k => D j k * q k)]
    simp_rw [← Finset.sum_mul, d2, one_mul]
    rw [hs, tot, sub_self, add_zero]
  have M := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key j k
  rw [R] at M
  rw [L]
  have : ∑ j, Real.negMulLog (p j) = - ∑ j, p j * Real.log (p j) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by rw [Real.negMulLog]; ring
  rw [this]; linarith

theorem entropy_diagonal (d : n → ℝ) :
    AbstractPhysics.AbstractStructure.QuantumTheory.entropy (Matrix.diagonal fun i => (d i : ℂ)) = ∑ i, Real.negMulLog (d i) := by
  have e : ∏ i, (Polynomial.X - Polynomial.C ((d i : ℂ)))
      = ((Finset.univ.val.map fun i => (d i : ℂ)).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.map_map]; rfl
  rw [AbstractPhysics.AbstractStructure.QuantumTheory.entropy, Matrix.charpoly_diagonal, e, Polynomial.roots_multiset_prod_X_sub_C, Multiset.map_map]
  simp

/-- The Gibbs state, by its definition with the matrix exponential. -/
noncomputable def gibbs (β : ℝ) (H : Matrix m m ℂ) : Matrix m m ℂ :=
  (NormedSpace.exp ((-β : ℂ) • H)).trace⁻¹ • NormedSpace.exp ((-β : ℂ) • H)

noncomputable def gw (β : ℝ) (E : m → ℝ) (r : m) : ℝ := Real.exp (-β * E r) / ∑ s, Real.exp (-β * E s)

theorem gibbs_spectral (β : ℝ) (H : Matrix m m ℂ) (hH : H.IsHermitian) :
    gibbs β H = (hH.eigenvectorUnitary : Matrix m m ℂ) * Matrix.diagonal (fun r => (gw β hH.eigenvalues r : ℂ))
      * (hH.eigenvectorUnitary : Matrix m m ℂ)ᴴ := by
  set V : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ) with hV
  have v1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have v2 : V * Vᴴ = 1 := mul_eq_one_comm.mp v1
  have s2 : H = V * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * Vᴴ := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  have inv : V⁻¹ = Vᴴ := Matrix.inv_eq_right_inv v2
  have e : NormedSpace.exp ((-β : ℂ) • H)
      = V * Matrix.diagonal (fun r => (Real.exp (-β * hH.eigenvalues r) : ℂ)) * Vᴴ := by
    have a : (-β : ℂ) • H = V * Matrix.diagonal (fun k => ((-β * hH.eigenvalues k : ℝ) : ℂ)) * V⁻¹ := by
      rw [inv]; conv_lhs => rw [s2]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      congr 3; ext k; simp
    rw [a, Matrix.exp_conj _ _ (IsUnit.of_mul_eq_one _ v2), Matrix.exp_diagonal, inv]
    congr 3; ext k
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  have t : (NormedSpace.exp ((-β : ℂ) • H)).trace = ((∑ s, Real.exp (-β * hH.eigenvalues s) : ℝ) : ℂ) := by
    rw [e, Matrix.trace_mul_cycle, v1, Matrix.one_mul, Matrix.trace_diagonal]; push_cast; rfl
  rw [gibbs, t, e, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
  congr 3; ext r; simp [gw, div_eq_inv_mul]

/-- **Statement 6 of P15 for matrices.** Any real `β`, any Hermitian `H` of the reservoir, any state `ρ`, any joint unitary. -/
theorem reservoir_inequality [Nonempty m] (β : ℝ) (H : Matrix m m ℂ) (hH : H.IsHermitian) (ρ : Matrix n n ℂ)
    (hρ : ρ.PosSemidef) (tρ : ρ.trace = 1) (U : Matrix (n × m) (n × m) ℂ) (hU : U * Uᴴ = 1) :
    0 ≤ AbstractPhysics.AbstractStructure.QuantumTheory.entropy (AbstractPhysics.AbstractStructure.QuantumTheory.partialTrace (U * kroneckerMap (· * ·) ρ (gibbs β H) * Uᴴ)) - AbstractPhysics.AbstractStructure.QuantumTheory.entropy ρ
      + β * ((kroneckerMap (· * ·) (1 : Matrix n n ℂ) H * (U * kroneckerMap (· * ·) ρ (gibbs β H) * Uᴴ)).trace.re
          - (H * gibbs β H).trace.re) := by
  set V : Matrix m m ℂ := (hH.eigenvectorUnitary : Matrix m m ℂ) with hV
  set E := hH.eigenvalues with hE
  set g := gw β E with hg
  have v1 : Vᴴ * V = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have v2 : V * Vᴴ = 1 := mul_eq_one_comm.mp v1
  have Zp : 0 < ∑ s, Real.exp (-β * E s) := Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have g0 : ∀ r, 0 < g r := fun r => div_pos (Real.exp_pos _) Zp
  have g1 : ∑ r, g r = 1 := by simp only [hg, gw]; rw [← Finset.sum_div, div_self Zp.ne']
  have lg : ∀ r, Real.log (g r) = -β * E r - Real.log (∑ s, Real.exp (-β * E s)) := fun r => by
    simp only [hg, gw]; rw [Real.log_div (Real.exp_pos _).ne' Zp.ne', Real.log_exp]
  have hγ : gibbs β H = V * Matrix.diagonal (fun r => (g r : ℂ)) * Vᴴ := gibbs_spectral β H hH
  have sH : Vᴴ * H * V = Matrix.diagonal (fun k => (E k : ℂ)) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  have pγ : (gibbs β H).PosSemidef := by
    rw [hγ]
    exact (Matrix.PosSemidef.diagonal fun r => by simpa using (g0 r).le).mul_mul_conjTranspose_same V
  have tγ : (gibbs β H).trace = 1 := by
    rw [hγ, Matrix.trace_mul_cycle, v1, Matrix.one_mul, Matrix.trace_diagonal]; exact_mod_cast g1
  -- energy of the reservoir before
  have eb : (H * gibbs β H).trace.re = ∑ r, g r * E r := by
    have : (H * gibbs β H).trace = (Matrix.diagonal (fun k => (E k : ℂ)) * Matrix.diagonal (fun r => (g r : ℂ))).trace := by
      rw [hγ, ← sH, Matrix.trace_mul_comm (Vᴴ * H * V)]
      rw [show H * (V * Matrix.diagonal (fun r => (g r : ℂ)) * Vᴴ) = (H * V * Matrix.diagonal (fun r => (g r : ℂ))) * Vᴴ by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, Matrix.trace_mul_comm (Matrix.diagonal _)]
      simp only [Matrix.mul_assoc]
    rw [this, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun r _ => by simp [mul_comm]
  -- entropy of the product state
  have Sprod : AbstractPhysics.AbstractStructure.QuantumTheory.entropy (kroneckerMap (· * ·) ρ (gibbs β H))
      = AbstractPhysics.AbstractStructure.QuantumTheory.entropy ρ - ∑ r, g r * Real.log (g r) := by
    set A : Matrix n n ℂ := (hρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) with hA
    set p := hρ.isHermitian.eigenvalues with hp
    have a1 : Aᴴ * A = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
    have a2 : A * Aᴴ = 1 := mul_eq_one_comm.mp a1
    have sρ : ρ = A * Matrix.diagonal (fun k => (p k : ℂ)) * Aᴴ := by
      have := hρ.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
    have p1 : ∑ k, p k = 1 := by
      have := hρ.isHermitian.trace_eq_sum_eigenvalues
      rw [tρ] at this; have h := congrArg Complex.re this; simpa using h.symm
    have W : kroneckerMap (· * ·) A V * (kroneckerMap (· * ·) A V)ᴴ = 1 := by
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, a2, v2, Matrix.one_kronecker_one]
    have e : kroneckerMap (· * ·) ρ (gibbs β H) = kroneckerMap (· * ·) A V
        * Matrix.diagonal (fun x : n × m => ((p x.1 * g x.2 : ℝ) : ℂ)) * (kroneckerMap (· * ·) A V)ᴴ := by
      have d : Matrix.diagonal (fun x : n × m => ((p x.1 * g x.2 : ℝ) : ℂ))
          = kroneckerMap (· * ·) (Matrix.diagonal (fun k => (p k : ℂ))) (Matrix.diagonal (fun r => (g r : ℂ))) := by
        rw [Matrix.diagonal_kronecker_diagonal]; congr 1; ext x; push_cast; rfl
      rw [d, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hγ]
      conv_lhs => rw [sρ]
    rw [e, AbstractPhysics.AbstractStructure.QuantumTheory.entropy_unitary _ _ W, entropy_diagonal, AbstractPhysics.AbstractStructure.QuantumTheory.entropy_eigenvalues ρ hρ.isHermitian,
      Fintype.sum_prod_type]
    simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [g1, one_mul]
    rw [p1, one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun r _ => by rw [Real.negMulLog]; ring
  set τ := U * kroneckerMap (· * ·) ρ (gibbs β H) * Uᴴ with hτd
  have pτ : τ.PosSemidef := (hρ.kronecker pγ).mul_mul_conjTranspose_same U
  have Sτ : AbstractPhysics.AbstractStructure.QuantumTheory.entropy τ = AbstractPhysics.AbstractStructure.QuantumTheory.entropy ρ - ∑ r, g r * Real.log (g r) := by
    rw [hτd, AbstractPhysics.AbstractStructure.QuantumTheory.entropy_unitary _ _ hU, Sprod]
  set σ := AbstractPhysics.AbstractStructure.QuantumTheory.partialTrace τ with hσd
  have pσ : σ.PosSemidef := AbstractPhysics.AbstractStructure.QuantumTheory.partial_trace_posSemidef τ pτ
  set B : Matrix n n ℂ := (pσ.isHermitian.eigenvectorUnitary : Matrix n n ℂ) with hB
  set s := pσ.isHermitian.eigenvalues with hs
  have b1 : Bᴴ * B = 1 := Unitary.coe_star_mul_self pσ.isHermitian.eigenvectorUnitary
  have b2 : B * Bᴴ = 1 := mul_eq_one_comm.mp b1
  have sσ : Bᴴ * σ * B = Matrix.diagonal (fun k => (s k : ℂ)) := by
    have := pσ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  set W := kroneckerMap (· * ·) B V with hWd
  have hW : W * Wᴴ = 1 := by
    rw [hWd, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, b2, v2, Matrix.one_kronecker_one]
  have hW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
  set M := Wᴴ * τ * W with hM
  have pM : M.PosSemidef := pτ.conjTranspose_mul_mul_same W
  have d0 : ∀ x, 0 ≤ (M x x).re := fun x => (Complex.le_def.mp (pM.diag_nonneg (i := x))).1
  -- first marginal
  have m1 : ∀ a, ∑ r, (M (a, r) (a, r)).re = s a := by
    intro a
    have f : (kroneckerMap (· * ·) (B * Matrix.single a a 1 * Bᴴ) (1 : Matrix m m ℂ) * τ).trace
        = (B * Matrix.single a a 1 * Bᴴ * σ).trace := AbstractPhysics.AbstractStructure.QuantumTheory.partial_trace_local_expectation _ τ
    have r1 : (B * Matrix.single a a 1 * Bᴴ * σ).trace = (s a : ℂ) := by
      rw [show B * Matrix.single a a 1 * Bᴴ * σ = B * (Matrix.single a a 1 * Bᴴ * σ) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show Matrix.single a a 1 * Bᴴ * σ * B = Matrix.single a a 1 * (Bᴴ * σ * B) by
          simp only [Matrix.mul_assoc], sσ]
      simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Matrix.diagonal_apply]
    have r2 : (kroneckerMap (· * ·) (B * Matrix.single a a 1 * Bᴴ) (1 : Matrix m m ℂ) * τ).trace
        = ∑ r, M (a, r) (a, r) := by
      have k : kroneckerMap (· * ·) (B * Matrix.single a a 1 * Bᴴ) (1 : Matrix m m ℂ)
          = W * kroneckerMap (· * ·) (Matrix.single a a (1 : ℂ)) (1 : Matrix m m ℂ) * Wᴴ := by
        rw [hWd, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, v2]
      rw [k, show W * kroneckerMap (· * ·) (Matrix.single a a (1 : ℂ)) (1 : Matrix m m ℂ) * Wᴴ * τ
        = W * (kroneckerMap (· * ·) (Matrix.single a a (1 : ℂ)) (1 : Matrix m m ℂ) * Wᴴ * τ) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm, show kroneckerMap (· * ·) (Matrix.single a a (1 : ℂ)) (1 : Matrix m m ℂ) * Wᴴ * τ * W
          = kroneckerMap (· * ·) (Matrix.single a a (1 : ℂ)) (1 : Matrix m m ℂ) * M by simp only [hM, Matrix.mul_assoc],
        AbstractPhysics.AbstractStructure.QuantumTheory.partial_trace_local_expectation]
      simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, AbstractPhysics.AbstractStructure.QuantumTheory.partialTrace, ite_and]
    have := congrArg Complex.re (r2.symm.trans (f.trans r1))
    simpa using this
  -- energy of the reservoir after
  have ea : (kroneckerMap (· * ·) (1 : Matrix n n ℂ) H * τ).trace.re = ∑ a, ∑ r, (M (a, r) (a, r)).re * E r := by
    have k : kroneckerMap (· * ·) (1 : Matrix n n ℂ) H
        = W * Matrix.diagonal (fun x : n × m => (E x.2 : ℂ)) * Wᴴ := by
      have d : Matrix.diagonal (fun x : n × m => (E x.2 : ℂ))
          = kroneckerMap (· * ·) (1 : Matrix n n ℂ) (Matrix.diagonal (fun r => (E r : ℂ))) := by
        rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]; simp
      rw [d, hWd, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        b2, ← sH]
      congr 1
      calc H = (V * Vᴴ) * H * (V * Vᴴ) := by rw [v2, Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [k, show W * Matrix.diagonal (fun x : n × m => (E x.2 : ℂ)) * Wᴴ * τ
      = W * (Matrix.diagonal (fun x : n × m => (E x.2 : ℂ)) * Wᴴ * τ) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm, show Matrix.diagonal (fun x : n × m => (E x.2 : ℂ)) * Wᴴ * τ * W
        = Matrix.diagonal (fun x : n × m => (E x.2 : ℂ)) * M by simp only [hM, Matrix.mul_assoc],
      Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul]; simp [mul_comm]
  have s0 : ∀ a, 0 ≤ s a := pσ.eigenvalues_nonneg
  have s1 : ∑ a, s a = 1 := by
    have h1 := pσ.isHermitian.trace_eq_sum_eigenvalues
    have h2 : σ.trace = 1 := by
      rw [hσd, AbstractPhysics.AbstractStructure.QuantumTheory.partial_trace_trace, hτd, Matrix.trace_mul_cycle, mul_eq_one_comm.mp hU, Matrix.one_mul,
        Matrix.trace_kronecker, tρ, tγ, one_mul]
    rw [h2] at h1; have h := congrArg Complex.re h1; simpa using h.symm
  have z : ∀ a r, s a = 0 → (M (a, r) (a, r)).re = 0 := fun a r h => by
    have := m1 a; rw [h, Finset.sum_eq_zero_iff_of_nonneg fun r _ => d0 _] at this
    exact this r (Finset.mem_univ r)
  have tM : ∑ x, (M x x).re = 1 := by rw [Fintype.sum_prod_type]; simp_rw [m1]; exact s1
  have K := klein_matrix τ W pτ hW (fun x => s x.1 * g x.2) (fun x => mul_nonneg (s0 _) (g0 _).le)
    (by rw [← hM, tM, Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, g1, mul_one]; exact s1)
    (fun x hx => z x.1 x.2 ((mul_eq_zero.mp hx).resolve_right (g0 _).ne'))
  rw [← hM, Fintype.sum_prod_type] at K
  have split : ∑ a, ∑ r, (M (a, r) (a, r)).re * Real.log (s a * g r)
      = ∑ a, s a * Real.log (s a) + (-β * ∑ a, ∑ r, (M (a, r) (a, r)).re * E r - Real.log (∑ s, Real.exp (-β * E s))) := by
    have t : ∀ a r, (M (a, r) (a, r)).re * Real.log (s a * g r) = (M (a, r) (a, r)).re * Real.log (s a)
        + (-β * ((M (a, r) (a, r)).re * E r) - (M (a, r) (a, r)).re * Real.log (∑ s, Real.exp (-β * E s))) := by
      intro a r
      by_cases h : s a = 0
      · simp [z a r h]
      · rw [Real.log_mul h (g0 r).ne', lg]; ring
    simp_rw [t, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, m1, s1, one_mul]
  rw [split, Sτ] at K
  have Sσ : AbstractPhysics.AbstractStructure.QuantumTheory.entropy σ = - ∑ a, s a * Real.log (s a) := by
    rw [AbstractPhysics.AbstractStructure.QuantumTheory.entropy_eigenvalues σ pσ.isHermitian, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by rw [Real.negMulLog]; ring
  have gl : ∑ r, g r * Real.log (g r) = -β * ∑ r, g r * E r - Real.log (∑ s, Real.exp (-β * E s)) := by
    simp_rw [lg, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, g1, one_mul, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun r _ => by ring
  rw [ea, eb, Sσ]
  rw [gl] at K
  linarith

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics
