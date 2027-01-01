import AbstractPhysics.QuantumPhysics.QuantumMechanics.CanonicalPairModel
import AbstractPhysics.AbstractStructure.Statistics.ProductStates
import AbstractPhysics.AbstractStructure.Statistics.AggregatedCovariance
import AbstractPhysics.AbstractStructure.Statistics.Covariance

/-!
# Canonical pairs at sites

Node of the theory: `QuantumPhysics.ManyBody`.
-/

namespace AbstractPhysics.QuantumPhysics.ManyBody

open AbstractPhysics.AbstractStructure.Statistics AbstractPhysics.QuantumPhysics.QuantumMechanics

section

set_option linter.style.longLine false

open scoped TensorProduct

/-- M4-X003. For every `N`: `N` canonical pairs with constant `2`, commuting across sites, in a
state for which the coordinates of different sites are uncorrelated. -/
theorem exists_canonical_family (N : ℕ) :
    ∃ (A : Type) (_ : Ring A) (_ : StarRing A) (_ : Algebra ℂ A) (_ : StarModule ℂ A)
      (s : State A) (X Y : Fin N → A),
      (∀ i, star (X i) = X i) ∧ (∀ i, star (Y i) = Y i)
        ∧ (∀ i j, X i * Y j - Y j * X i
            = if i = j then (Complex.I * ((2 : ℝ) : ℂ)) • (1 : A) else 0)
        ∧ (∀ i j, s.cov (X i) (X j) = if i = j then 1 else 0) := by
  induction N with
  | zero =>
    exact ⟨Fock.Alg, inferInstance, inferInstance, inferInstance, inferInstance, Fock.state,
      Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨A, i1, i2, i3, i4, s, X, Y, hX, hY, hc, hcov⟩ := ih
    refine ⟨A ⊗[ℂ] Fock.Alg, inferInstance, inferInstance, inferInstance, inferInstance,
      s.tensor Fock.state,
      Fin.snoc (fun j => X j ⊗ₜ[ℂ] (1 : Fock.Alg)) ((1 : A) ⊗ₜ[ℂ] Fock.x),
      Fin.snoc (fun j => Y j ⊗ₜ[ℂ] (1 : Fock.Alg)) ((1 : A) ⊗ₜ[ℂ] Fock.y), ?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, TensorProduct.star_tmul, star_one, Fock.x_star]
      · rw [Fin.snoc_castSucc, TensorProduct.star_tmul, star_one, hX]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, TensorProduct.star_tmul, star_one, Fock.y_star]
      · rw [Fin.snoc_castSucc, TensorProduct.star_tmul, star_one, hY]
    · intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [Fin.snoc_last, Fin.snoc_last, if_pos rfl, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, ← TensorProduct.tmul_sub, Fock.canonical_pair,
            TensorProduct.tmul_smul, mul_one, Algebra.TensorProduct.one_def]
        · rw [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last j').ne',
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            mul_one, mul_one, one_mul, sub_self]
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [Fin.snoc_castSucc, Fin.snoc_last, if_neg (Fin.castSucc_lt_last i').ne,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
            mul_one, mul_one, one_mul, sub_self]
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.sub_tmul, hc]
          by_cases h : i' = j'
          · rw [if_pos h, if_pos (by rw [h]), ← TensorProduct.smul_tmul',
              Algebra.TensorProduct.one_def]
          · rw [if_neg h, if_neg (fun e => h (Fin.castSucc_injective _ e)),
              TensorProduct.zero_tmul]
    · intro i j
      have hx : Fock.state.cov Fock.x Fock.x = 1 := by
        rw [State.cov_eq, Fock.x_star, Fock.state_x_sq, Fock.state_x]; simp
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [Fin.snoc_last, if_pos rfl, State.tensor_cov_right, hx]
        · rw [Fin.snoc_last, Fin.snoc_castSucc, if_neg (Fin.castSucc_lt_last j').ne',
            ← State.cov_conj, State.tensor_cov, map_zero]
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · rw [Fin.snoc_castSucc, Fin.snoc_last, if_neg (Fin.castSucc_lt_last i').ne,
            State.tensor_cov]
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, State.tensor_cov_left, hcov]
          by_cases h : i' = j'
          · rw [if_pos h, if_pos (by rw [h])]
          · rw [if_neg h, if_neg (fun e => h (Fin.castSucc_injective _ e))]

/-- M4-X003. Concentration with a fixed commutator, in a model, for every `N ≠ 0`: there are a
state and canonical pairs as above such that the mean `A_N = N⁻¹ Σ Xᵢ` has variance `1/N`. -/
theorem exists_concentrating_family (N : ℕ) (hN : N ≠ 0) :
    ∃ (A : Type) (_ : Ring A) (_ : StarRing A) (_ : Algebra ℂ A) (_ : StarModule ℂ A)
      (s : State A) (X Y : Fin N → A),
      (∀ i j, X i * Y j - Y j * X i
          = if i = j then (Complex.I * ((2 : ℝ) : ℂ)) • (1 : A) else 0)
        ∧ s.cov (∑ i, ((N : ℂ)⁻¹) • X i) (∑ i, ((N : ℂ)⁻¹) • X i) = 1 / N := by
  obtain ⟨A, i1, i2, i3, i4, s, X, Y, _, _, hc, hcov⟩ := exists_canonical_family N
  exact ⟨A, i1, i2, i3, i4, s, X, Y, hc, s.cov_mean_orthogonal N hN X 1 hcov⟩

end

end AbstractPhysics.QuantumPhysics.ManyBody
