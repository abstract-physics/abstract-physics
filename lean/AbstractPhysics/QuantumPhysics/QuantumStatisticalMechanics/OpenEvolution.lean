import Mathlib
import AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates
import AbstractPhysics.AbstractStructure.QuantumTheory.SpectralEntropy
import AbstractPhysics.AbstractStructure.Statistics.FiniteEntropy

/-!
# Open evolution

Node of the theory: `QuantumPhysics.QuantumStatisticalMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

open AbstractPhysics.AbstractStructure.QuantumTheory AbstractPhysics.AbstractStructure.Statistics

section

open Matrix Finset

open scoped ComplexOrder

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- spectral data of a density matrix and of its image give the hypothesis of `unital_eigenvalue_map` -/
theorem image_diagonal (K : κ → Matrix n n ℂ) (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (e : σ = ∑ i, K i * ρ * (K i)ᴴ) :
    Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ))
      = ∑ i, ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * K i * (hρ.eigenvectorUnitary : Matrix n n ℂ))
          * Matrix.diagonal (fun k => (hρ.eigenvalues k : ℂ))
          * ((hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * K i * (hρ.eigenvectorUnitary : Matrix n n ℂ))ᴴ := by
  have s1 : Matrix.diagonal (fun j => (hσ.eigenvalues j : ℂ))
      = (hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * σ * (hσ.eigenvectorUnitary : Matrix n n ℂ) := by
    have := hσ.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this.symm
  have s2 : ρ = (hρ.eigenvectorUnitary : Matrix n n ℂ) * Matrix.diagonal (fun k => (hρ.eigenvalues k : ℂ))
      * (hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ := by
    have := hρ.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  rw [s1]
  generalize (hσ.eigenvectorUnitary : Matrix n n ℂ) = U
  generalize (hρ.eigenvectorUnitary : Matrix n n ℂ) = V at s2 ⊢
  generalize Matrix.diagonal (fun k => (hρ.eigenvalues k : ℂ)) = L at s2 ⊢
  rw [e, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [s2]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- If every `K i` commutes with the energy, the mean energy is kept. -/
theorem energy_kept_of_commute (K : κ → Matrix n n ℂ) (H ρ : Matrix n n ℂ) (h2 : ∑ i, (K i)ᴴ * K i = 1)
    (hc : ∀ i, H * K i = K i * H) : (H * ∑ i, K i * ρ * (K i)ᴴ).trace = (H * ρ).trace := by
  rw [Finset.mul_sum, Matrix.trace_sum]
  have : ∀ i, (H * (K i * ρ * (K i)ᴴ)).trace = ((K i)ᴴ * K i * (H * ρ)).trace := fun i => by
    calc _ = ((H * K i) * ρ * (K i)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (K i * (H * ρ) * (K i)ᴴ).trace := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_cycle]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, h2, one_mul]

/-- Core of the second-law inequality (Klein) in the weights of two eigenbases. -/
theorem klein_weights (D : n → n → ℝ) (p q : n → ℝ) (hD : ∀ j k, 0 ≤ D j k) (hr : ∀ j, ∑ k, D j k = 1)
    (hc : ∀ k, ∑ j, D j k = 1) (hp : ∀ j, 0 ≤ p j) (hq : ∀ k, 0 < q k) (hs : ∑ j, p j = ∑ k, q k) :
    ∑ j, ∑ k, D j k * (p j * Real.log (q k)) ≤ ∑ j, p j * Real.log (p j) := by
  have key : ∀ j k, p j * Real.log (q k) ≤ p j * Real.log (p j) + (q k - p j) := by
    intro j k
    rcases (hp j).eq_or_lt with h | h
    · rw [← h]; simpa using (hq k).le
    · have := Real.log_le_sub_one_of_pos (div_pos (hq k) h)
      rw [Real.log_div (hq k).ne' h.ne'] at this
      have h2 := mul_le_mul_of_nonneg_left this h.le
      have h3 : p j * (q k / p j - 1) = q k - p j := by field_simp
      rw [h3] at h2; linarith
  calc _ ≤ ∑ j, ∑ k, D j k * (p j * Real.log (p j) + (q k - p j)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (key j k) (hD j k)
    _ = ∑ j, p j * Real.log (p j) + (∑ k, q k - ∑ j, p j) := by
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hr, one_mul]
        rw [Finset.sum_comm (f := fun j k => D j k * q k)]
        simp_rw [← Finset.sum_mul, hc, one_mul]
    _ = _ := by rw [hs, sub_self, add_zero]

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

open AbstractPhysics.AbstractStructure.QuantumTheory AbstractPhysics.AbstractStructure.Statistics

section

open Finset Matrix

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- The weights of an operation in two bases. -/
noncomputable def opWeights (A : κ → Matrix n n ℂ) (j k : n) : ℝ := ∑ i, Complex.normSq (A i j k)

theorem opWeights_nonneg (A : κ → Matrix n n ℂ) (j k : n) : 0 ≤ opWeights A j k :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem unital_weights_doubly_stochastic (A : κ → Matrix n n ℂ)
    (h1 : ∑ i, A i * (A i)ᴴ = 1) (h2 : ∑ i, (A i)ᴴ * A i = 1) :
    (∀ j, ∑ k, opWeights A j k = 1) ∧ (∀ k, ∑ j, opWeights A j k = 1) := by
  constructor
  · intro j
    have h := congrFun (congrFun h1 j) j
    rw [Matrix.sum_apply, Matrix.one_apply_eq] at h
    have hre := congrArg Complex.re h
    rw [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    simp only [opWeights]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj]; simp
  · intro k
    have h := congrFun (congrFun h2 k) k
    rw [Matrix.sum_apply, Matrix.one_apply_eq] at h
    have hre := congrArg Complex.re h
    rw [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    simp only [opWeights]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj]; simp

theorem unital_eigenvalue_map (A : κ → Matrix n n ℂ) (lam mu : n → ℝ)
    (h : Matrix.diagonal (fun j => (mu j : ℂ)) = ∑ i, A i * Matrix.diagonal (fun k => (lam k : ℂ)) * (A i)ᴴ) (j : n) :
    mu j = ∑ k, opWeights A j k * lam k := by
  have hj := congrFun (congrFun h j) j
  rw [Matrix.diagonal_apply_eq, Matrix.sum_apply] at hj
  have hre := congrArg Complex.re hj
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre]
  simp only [opWeights, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def]
  have : A i j k * (lam k : ℂ) * (starRingEnd ℂ) (A i j k) = ((Complex.normSq (A i j k) * lam k : ℝ) : ℂ) := by
    rw [mul_right_comm, Complex.mul_conj]; push_cast; ring
  rw [this, Complex.ofReal_re]

theorem unital_entropy (A : κ → Matrix n n ℂ) (lam mu : n → ℝ)
    (h1 : ∑ i, A i * (A i)ᴴ = 1) (h2 : ∑ i, (A i)ᴴ * A i = 1) (hlam : ∀ k, 0 ≤ lam k)
    (h : Matrix.diagonal (fun j => (mu j : ℂ)) = ∑ i, A i * Matrix.diagonal (fun k => (lam k : ℂ)) * (A i)ᴴ) :
    AbstractPhysics.AbstractStructure.Statistics.shannon lam ≤ AbstractPhysics.AbstractStructure.Statistics.shannon mu := by
  have hd := unital_weights_doubly_stochastic A h1 h2
  have e : mu = fun j => ∑ k, opWeights A j k * lam k := funext fun j => unital_eigenvalue_map A lam mu h j
  rw [e]
  exact AbstractPhysics.AbstractStructure.Statistics.doubly_stochastic_entropy (opWeights A) lam (opWeights_nonneg A) hd.1 hd.2 hlam

theorem conjugated_kraus_conditions (K : κ → Matrix n n ℂ) (U V : Matrix n n ℂ)
    (hU : Uᴴ * U = 1) (hV : V * Vᴴ = 1) (hV' : Vᴴ * V = 1) (hU' : U * Uᴴ = 1)
    (h1 : ∑ i, K i * (K i)ᴴ = 1) (h2 : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ i, (Uᴴ * K i * V) * (Uᴴ * K i * V)ᴴ = 1 ∧ ∑ i, (Uᴴ * K i * V)ᴴ * (Uᴴ * K i * V) = 1 := by
  constructor
  · have e : ∀ i, (Uᴴ * K i * V) * (Uᴴ * K i * V)ᴴ = Uᴴ * (K i * (K i)ᴴ) * U := by
      intro i
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Uᴴ * K i * V * (Vᴴ * ((K i)ᴴ * U)) = Uᴴ * K i * (V * Vᴴ) * (K i)ᴴ * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (K i * (K i)ᴴ) * U := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    simp_rw [e]
    rw [← Finset.sum_mul, ← Finset.mul_sum, h1, Matrix.mul_one, hU]
  · have e : ∀ i, (Uᴴ * K i * V)ᴴ * (Uᴴ * K i * V) = Vᴴ * ((K i)ᴴ * K i) * V := by
      intro i
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Vᴴ * ((K i)ᴴ * U) * (Uᴴ * K i * V) = Vᴴ * (K i)ᴴ * (U * Uᴴ) * K i * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * ((K i)ᴴ * K i) * V := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
    simp_rw [e]
    rw [← Finset.sum_mul, ← Finset.mul_sum, h2, Matrix.mul_one, hV']

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

open AbstractPhysics.AbstractStructure.QuantumTheory AbstractPhysics.AbstractStructure.Statistics

section

open Matrix Finset

open scoped ComplexOrder

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

theorem unital_weights (K : κ → Matrix n n ℂ) (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (e : σ = ∑ i, K i * ρ * (K i)ᴴ) (h1 : ∑ i, K i * (K i)ᴴ = 1) (h2 : ∑ i, (K i)ᴴ * K i = 1) :
    ∃ D : n → n → ℝ, (∀ j k, 0 ≤ D j k) ∧ (∀ j, ∑ k, D j k = 1) ∧ (∀ k, ∑ j, D j k = 1)
      ∧ ∀ j, hσ.eigenvalues j = ∑ k, D j k * hρ.eigenvalues k := by
  have u1 : (hσ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hσ.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self hσ.eigenvectorUnitary
  have u2 : (hρ.eigenvectorUnitary : Matrix n n ℂ)ᴴ * (hρ.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have c := AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.conjugated_kraus_conditions K _ _ u1 (mul_eq_one_comm.mp u2) u2 (mul_eq_one_comm.mp u1) h1 h2
  have d := AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.unital_weights_doubly_stochastic _ c.1 c.2
  exact ⟨_, AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.opWeights_nonneg _, d.1, d.2,
    AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.unital_eigenvalue_map _ _ _ (image_diagonal K ρ σ hρ hσ e)⟩

/-- Statement 2 of P15 for matrices. -/
theorem unital_entropy_matrix (K : κ → Matrix n n ℂ) (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef)
    (h1 : ∑ i, K i * (K i)ᴴ = 1) (h2 : ∑ i, (K i)ᴴ * K i = 1) :
    AbstractPhysics.AbstractStructure.QuantumTheory.entropy ρ ≤ AbstractPhysics.AbstractStructure.QuantumTheory.entropy (∑ i, K i * ρ * (K i)ᴴ) := by
  have hσ := (AbstractPhysics.AbstractStructure.QuantumTheory.kraus_posSemidef K ρ hρ).isHermitian
  obtain ⟨D, d0, d1, d2, d3⟩ := unital_weights K ρ _ hρ.isHermitian hσ rfl h1 h2
  rw [AbstractPhysics.AbstractStructure.QuantumTheory.entropy_eigenvalues _ hρ.isHermitian, AbstractPhysics.AbstractStructure.QuantumTheory.entropy_eigenvalues _ hσ]
  simp_rw [d3]
  exact AbstractPhysics.AbstractStructure.Statistics.doubly_stochastic_entropy D _ d0 d1 d2 hρ.eigenvalues_nonneg

/-- The largest eigenvalue does not rise. -/
theorem unital_eigenvalue_le (K : κ → Matrix n n ℂ) (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (e : σ = ∑ i, K i * ρ * (K i)ᴴ) (h1 : ∑ i, K i * (K i)ᴴ = 1) (h2 : ∑ i, (K i)ᴴ * K i = 1)
    (M : ℝ) (hM : ∀ k, hρ.eigenvalues k ≤ M) (j : n) : hσ.eigenvalues j ≤ M := by
  obtain ⟨D, d0, d1, _, d3⟩ := unital_weights K ρ σ hρ hσ e h1 h2
  rw [d3]
  calc _ ≤ ∑ k, D j k * M := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hM k) (d0 j k)
    _ = M := by rw [← Finset.sum_mul, d1, one_mul]

/-- The sum of the squared eigenvalues does not rise. -/
theorem unital_purity (K : κ → Matrix n n ℂ) (ρ σ : Matrix n n ℂ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (e : σ = ∑ i, K i * ρ * (K i)ᴴ) (h1 : ∑ i, K i * (K i)ᴴ = 1) (h2 : ∑ i, (K i)ᴴ * K i = 1) :
    ∑ j, hσ.eigenvalues j ^ 2 ≤ ∑ k, hρ.eigenvalues k ^ 2 := by
  obtain ⟨D, d0, d1, d2, d3⟩ := unital_weights K ρ σ hρ hσ e h1 h2
  have J : ∀ j, hσ.eigenvalues j ^ 2 ≤ ∑ k, D j k * hρ.eigenvalues k ^ 2 := fun j => by
    rw [d3]
    have v : 0 ≤ ∑ k, D j k * (hρ.eigenvalues k - ∑ l, D j l * hρ.eigenvalues l) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (d0 j k) (sq_nonneg _)
    set m := ∑ l, D j l * hρ.eigenvalues l with hm
    have ex : ∑ k, D j k * (hρ.eigenvalues k - m) ^ 2 = ∑ k, D j k * hρ.eigenvalues k ^ 2 - m ^ 2 := by
      have : ∀ k, D j k * (hρ.eigenvalues k - m) ^ 2
          = D j k * hρ.eigenvalues k ^ 2 - 2 * m * (D j k * hρ.eigenvalues k) + m ^ 2 * D j k := fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, d1, ← hm]; ring
    linarith
  calc _ ≤ ∑ j, ∑ k, D j k * hρ.eigenvalues k ^ 2 := Finset.sum_le_sum fun j _ => J j
    _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, d2, one_mul]

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics
