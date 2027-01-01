import Mathlib

/-!
# Composite states

Node of the theory: `AbstractStructure.QuantumTheory`.
-/

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Matrix

open scoped ComplexOrder

universe u

variable {n m κ : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Fintype κ]

/-- Partial transpose on the second part. -/
def partialTranspose (ρ : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun p q => ρ (p.1, q.2) (q.1, p.2)

/-- Mixed states: a sum of products of positive matrices keeps positivity under the partial transpose. -/
theorem separable_partialTranspose (A : κ → Matrix n n ℂ) (B : κ → Matrix m m ℂ)
    (hA : ∀ a, (A a).PosSemidef) (hB : ∀ a, (B a).PosSemidef) :
    (partialTranspose (∑ a, Matrix.kroneckerMap (· * ·) (A a) (B a))).PosSemidef := by
  have e : partialTranspose (∑ a, Matrix.kroneckerMap (· * ·) (A a) (B a))
      = ∑ a, Matrix.kroneckerMap (· * ·) (A a) (B a)ᵀ := by
    ext p q; simp [partialTranspose, Matrix.sum_apply]
  rw [e]
  exact Matrix.posSemidef_sum _ fun a _ => (hA a).kronecker (hB a).transpose

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Matrix

open scoped ComplexOrder

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

theorem unitary_conj_charpoly (U ρ : Matrix n n ℂ) (hU : U * Uᴴ = 1) :
    (U * ρ * Uᴴ).charpoly = ρ.charpoly := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  let u : (Matrix n n ℂ)ˣ := ⟨U, Uᴴ, hU, hU'⟩
  have := Matrix.charpoly_units_conj u ρ
  have hinv : U⁻¹ = Uᴴ := Matrix.inv_eq_right_inv hU
  simpa [u, hinv] using this

theorem unitary_conj_trace_pow (U ρ : Matrix n n ℂ) (hU : U * Uᴴ = 1) (k : ℕ) :
    ((U * ρ * Uᴴ) ^ k).trace = (ρ ^ k).trace := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.mp hU
  have e : (U * ρ * Uᴴ) ^ k = U * ρ ^ k * Uᴴ := by
    induction k with
    | zero => simp [hU]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc U * ρ ^ k * Uᴴ * (U * ρ * Uᴴ) = U * ρ ^ k * (Uᴴ * U) * ρ * Uᴴ := by noncomm_ring
        _ = U * (ρ ^ k * ρ) * Uᴴ := by rw [hU']; noncomm_ring
  rw [e, Matrix.trace_mul_cycle, hU', one_mul]

/-- The partial trace over the second factor. -/
def partialTrace (ρ : Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ :=
  fun i j => ∑ k, ρ (i, k) (j, k)

/-- `tr((A ⊗ 1) ρ) = tr(A · tr₂ ρ)`. -/
theorem partial_trace_local_expectation (A : Matrix n n ℂ) (ρ : Matrix (n × m) (n × m) ℂ) :
    ((Matrix.kroneckerMap (· * ·) A (1 : Matrix m m ℂ)) * ρ).trace = (A * partialTrace ρ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply, partialTrace,
    Fintype.sum_prod_type, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]

theorem partial_trace_trace (ρ : Matrix (n × m) (n × m) ℂ) : (partialTrace ρ).trace = ρ.trace := by
  simp [Matrix.trace, Matrix.diag, partialTrace, Fintype.sum_prod_type]

/-- The map that keeps the second label `k`: `(V k) i (j, l) = 1` exactly when `i = j` and `l = k`. -/
def keepSecond (k : m) : Matrix n (n × m) ℂ := fun i p => if i = p.1 ∧ p.2 = k then 1 else 0

theorem partial_trace_eq_sum_compressions (ρ : Matrix (n × m) (n × m) ℂ) :
    partialTrace ρ
      = ∑ k : m, (keepSecond k : Matrix n (n × m) ℂ) * ρ * Matrix.conjTranspose (keepSecond k : Matrix n (n × m) ℂ) := by
  ext i j
  simp only [partialTrace, Matrix.sum_apply, Matrix.mul_apply, keepSecond, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Finset.filter_eq, Finset.filter_and, ite_and]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ k) h
  · intro b _ hb
    have : ¬ j = b := fun e => hb e.symm
    simp [this]
  · intro h; exact absurd (Finset.mem_univ j) h

theorem partial_trace_posSemidef (ρ : Matrix (n × m) (n × m) ℂ) (h : ρ.PosSemidef) :
    (partialTrace ρ).PosSemidef := by
  rw [partial_trace_eq_sum_compressions]
  exact Matrix.posSemidef_sum _ fun k _ =>
    h.mul_mul_conjTranspose_same (keepSecond k : Matrix n (n × m) ℂ)

theorem kraus_posSemidef {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ)
    (h : ρ.PosSemidef) : (∑ a, K a * ρ * (K a)ᴴ).PosSemidef := by
  refine Matrix.posSemidef_sum _ fun a _ => ?_
  exact h.mul_mul_conjTranspose_same (K a)

theorem kraus_trace_preserved {ι : Type*} [Fintype ι] (K : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ)
    (hK : ∑ a, (K a)ᴴ * K a = 1) : (∑ a, K a * ρ * (K a)ᴴ).trace = ρ.trace := by
  rw [Matrix.trace_sum]
  have : ∀ a, (K a * ρ * (K a)ᴴ).trace = ((K a)ᴴ * K a * ρ).trace := fun a => by
    rw [Matrix.trace_mul_cycle]
  simp_rw [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, one_mul]

theorem projection_update_posSemidef (P ρ : Matrix n n ℂ) (hP : Pᴴ = P) (h : ρ.PosSemidef) :
    (P * ρ * P).PosSemidef := by
  have := h.mul_mul_conjTranspose_same P
  rwa [hP] at this

theorem projection_update_repeats (P ρ : Matrix n n ℂ) (hP2 : P * P = P) :
    P * (P * ρ * P) * P = P * ρ * P := by
  calc P * (P * ρ * P) * P = (P * P) * ρ * (P * P) := by noncomm_ring
    _ = P * ρ * P := by rw [hP2]

/-- Different outcomes exclude each other after the update. -/
theorem projection_update_excludes (P Q ρ : Matrix n n ℂ) (hPQ : Q * P = 0) :
    Q * (P * ρ * P) * Q = 0 := by
  calc Q * (P * ρ * P) * Q = (Q * P) * ρ * P * Q := by noncomm_ring
    _ = 0 := by rw [hPQ]; simp

/-- The probabilities `tr(P_a ρ)` of a complete family of projections sum to the trace. -/
theorem outcome_weights_sum {ι : Type*} [Fintype ι] (P : ι → Matrix n n ℂ) (ρ : Matrix n n ℂ)
    (hc : ∑ a, P a = 1) : ∑ a, (P a * ρ).trace = ρ.trace := by
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hc, one_mul]

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
theorem product_iff_minors (ψ : n → m → ℂ) :
    (∃ a : n → ℂ, ∃ b : m → ℂ, ∀ i j, ψ i j = a i * b j)
      ↔ ∀ i k j l, ψ i j * ψ k l = ψ i l * ψ k j := by
  constructor
  · rintro ⟨a, b, h⟩ i k j l
    rw [h, h, h, h]; ring
  · intro h
    by_cases h0 : ∀ i j, ψ i j = 0
    · exact ⟨fun _ => 0, fun _ => 0, fun i j => by simp [h0 i j]⟩
    · push_neg at h0
      obtain ⟨i0, j0, hne⟩ := h0
      refine ⟨fun i => ψ i j0, fun j => ψ i0 j / ψ i0 j0, fun i j => ?_⟩
      have := h i i0 j j0
      field_simp
      linear_combination this

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Matrix

open scoped ComplexOrder

universe u

variable {n m κ : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Fintype κ]

theorem partialTrace_product (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    partialTrace (Matrix.kroneckerMap (· * ·) A B) = B.trace • A := by
  ext i j
  simp [partialTrace, Matrix.trace, Finset.sum_mul, mul_comm, Finset.mul_sum]

theorem product_state (A : Matrix n n ℂ) (B : Matrix m m ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (tA : A.trace = 1) (tB : B.trace = 1) :
    (Matrix.kroneckerMap (· * ·) A B).PosSemidef ∧ (Matrix.kroneckerMap (· * ·) A B).trace = 1 :=
  ⟨hA.kronecker hB, by rw [← partial_trace_trace, partialTrace_product, tB, one_smul, tA]⟩

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Matrix

open scoped ComplexOrder

universe u

/-- Reduced dynamics of an open system: the part of a joint unitary evolution of a product state is a state. -/
theorem reduced_dynamics_state {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (U : Matrix (n × m) (n × m) ℂ) (hU : U * Uᴴ = 1) (ρ : Matrix n n ℂ) (σ : Matrix m m ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (tρ : ρ.trace = 1) (tσ : σ.trace = 1) :
    (partialTrace (U * Matrix.kroneckerMap (· * ·) ρ σ * Uᴴ)).PosSemidef
      ∧ (partialTrace (U * Matrix.kroneckerMap (· * ·) ρ σ * Uᴴ)).trace = 1 := by
  obtain ⟨h1, h2⟩ := product_state ρ σ hρ hσ tρ tσ
  refine ⟨partial_trace_posSemidef _ (h1.mul_mul_conjTranspose_same U), ?_⟩
  have := unitary_conj_trace_pow U (Matrix.kroneckerMap (· * ·) ρ σ) hU 1
  rw [partial_trace_trace]; simpa [h2] using this

end

end AbstractPhysics.AbstractStructure.QuantumTheory
