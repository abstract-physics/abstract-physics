import Mathlib

/-!
# Labels

Node of the theory: `AbstractStructure.QuantumTheory`.
-/

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- (P12, st. 6 as worded: "the label does not change") needs neither symmetry nor a real label. -/
theorem label_kept (A B : E →ₗ[ℂ] E) (hAB : ∀ x, A (B x) = B (A x)) (ψ : E) (lam : ℂ)
    (hψ : A ψ = lam • ψ) : A (B ψ) = lam • B ψ := by
  rw [hAB, hψ, map_smul]

/-- (P12, st. 8, second part) In a sector of dimension one two unit vectors differ by a phase. -/
theorem complete_label_names_state_up_to_phase (A : E →ₗ[ℂ] E) (lam : ℂ)
    (h1 : Module.finrank ℂ (Module.End.eigenspace A lam) = 1) (φ ψ : E)
    (hφ : A φ = lam • φ) (hψ : A ψ = lam • ψ) (nφ : ‖φ‖ = 1) (nψ : ‖ψ‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • φ := by
  have mφ : φ ∈ Module.End.eigenspace A lam := Module.End.mem_eigenspace_iff.mpr hφ
  have mψ : ψ ∈ Module.End.eigenspace A lam := Module.End.mem_eigenspace_iff.mpr hψ
  have hφ0 : (⟨φ, mφ⟩ : Module.End.eigenspace A lam) ≠ 0 := by
    intro h; have : φ = 0 := congrArg Subtype.val h; rw [this, norm_zero] at nφ; exact zero_ne_one nφ
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hφ0).mp h1 ⟨ψ, mψ⟩
  have hc' : c • φ = ψ := congrArg Subtype.val hc
  refine ⟨c, ?_, hc'.symm⟩
  have : ‖c‖ * ‖φ‖ = ‖ψ‖ := by rw [← norm_smul, hc']
  rw [nφ, nψ, mul_one] at this; exact this

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem selection_rule (A B : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (hAB : ∀ x, A (B x) = B (A x))
    (φ ψ : E) (μ lam : ℝ) (hφ : A φ = (μ : ℂ) • φ) (hψ : A ψ = (lam : ℂ) • ψ) (hne : μ ≠ lam) :
    inner ℂ φ (B ψ) = 0 := by
  have h1 : inner ℂ (A φ) (B ψ) = inner ℂ φ (A (B ψ)) := hA φ (B ψ)
  rw [hφ, hAB, hψ, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
  have h2 : ((μ : ℂ) - lam) * inner ℂ φ (B ψ) = 0 := by rw [sub_mul, h1, sub_self]
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd (by exact_mod_cast sub_eq_zero.mp h) hne
  · exact h

theorem sector_weights_determine_expectation {ι : Type*} [Fintype ι] [DecidableEq ι] (A : E →ₗ[ℂ] E)
    (ψ : ι → E) (lam : ι → ℝ) (hA : ∀ i, A (ψ i) = (lam i : ℂ) • ψ i)
    (horth : ∀ i j, i ≠ j → inner ℂ (ψ i) (ψ j) = 0) :
    inner ℂ (∑ i, ψ i) (A (∑ i, ψ i)) = ∑ i, (lam i : ℂ) * (‖ψ i‖ ^ 2 : ℝ) := by
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [hA, inner_smul_right, inner_self_eq_norm_sq_to_K]; first | rfl | simp | (push_cast; rfl)
  · intro j _ hj
    rw [hA, inner_smul_right, horth i j (Ne.symm hj), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem degenerate_not_distinguished (A : E →ₗ[ℂ] E) (φ ψ : E) (lam : ℝ)
    (hφ : A φ = (lam : ℂ) • φ) (hψ : A ψ = (lam : ℂ) • ψ) (h1 : ‖φ‖ = 1) (h2 : ‖ψ‖ = 1) :
    inner ℂ φ (A φ) = inner ℂ ψ (A ψ) := by
  rw [hφ, hψ, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, h1, h2]

end

end AbstractPhysics.AbstractStructure.QuantumTheory

namespace AbstractPhysics.AbstractStructure.QuantumTheory

section

open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- (P12, st. 5) Eigenvectors of a symmetric operator with different labels are orthogonal. -/
theorem different_labels_orthogonal (A : E →ₗ[ℂ] E) (hA : A.IsSymmetric) (φ ψ : E) (μ lam : ℝ)
    (hφ : A φ = (μ : ℂ) • φ) (hψ : A ψ = (lam : ℂ) • ψ) (hne : μ ≠ lam) : inner ℂ φ ψ = 0 := by
  have := AbstractPhysics.AbstractStructure.QuantumTheory.selection_rule A LinearMap.id hA (fun _ => rfl) φ ψ μ lam hφ hψ hne
  simpa using this

/-- (P12, st. 7, for polynomials: the weights are `p(λ_i)`, not `λ_i`) the case of the square. -/
theorem sector_weights_square {ι : Type*} [Fintype ι] [DecidableEq ι] (A : E →ₗ[ℂ] E)
    (ψ : ι → E) (lam : ι → ℝ) (hA : ∀ i, A (ψ i) = (lam i : ℂ) • ψ i)
    (horth : ∀ i j, i ≠ j → inner ℂ (ψ i) (ψ j) = 0) :
    inner ℂ (∑ i, ψ i) (A (A (∑ i, ψ i))) = ∑ i, ((lam i ^ 2 : ℝ) : ℂ) * (‖ψ i‖ ^ 2 : ℝ) := by
  have h2 : ∀ i, (A ∘ₗ A) (ψ i) = ((lam i ^ 2 : ℝ) : ℂ) • ψ i := by
    intro i; simp only [LinearMap.comp_apply, hA, map_smul, smul_smul]; push_cast; ring_nf
  simpa using AbstractPhysics.AbstractStructure.QuantumTheory.sector_weights_determine_expectation (A ∘ₗ A) ψ (fun i => lam i ^ 2) h2 horth

end

end AbstractPhysics.AbstractStructure.QuantumTheory
