import Mathlib
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.ClosedFormOperator
import AbstractPhysics.QuantumPhysics.QuantumMechanics.NormConservation
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.FormsAndWeights

/-!
# Operator of sum

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

open AbstractPhysics.QuantumPhysics.QuantumMechanics

section

open InnerProductSpace ContinuousLinearMap Topology

theorem prod_vanishes {X ι : Type*} (s : Finset ι) (f : ι → X → ℂ)
    (h : ⋂ i ∈ s, Function.support (f i) = ∅) (x : X) : ∏ i ∈ s, f i x = 0 := by
  by_contra hne
  have hx : x ∈ ⋂ i ∈ s, Function.support (f i) := by
    simp only [Set.mem_iInter, Function.mem_support]
    exact fun i hi => Finset.prod_ne_zero_iff.mp hne i hi
  rw [h] at hx; exact hx

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

open AbstractPhysics.QuantumPhysics.QuantumMechanics

section

open InnerProductSpace ContinuousLinearMap Topology

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem ham_mem (j : V →L[ℂ] H) (f : H) : j (adjoint j f) ∈ (Ham j).domain := by
  change _ ∈ (T j).inverse.domain
  rw [LinearPMap.inverse_domain]; exact ⟨⟨f, trivial⟩, rfl⟩

theorem ham_val (j : V →L[ℂ] H) (hj : DenseRange j) (f : H) :
    Ham j ⟨_, ham_mem j f⟩ = f - j (adjoint j f) := by
  have hk : (T j).ker = ⊥ := by
    rw [LinearPMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (R_injective j hj x hx)
  have : (T j).inverse ⟨_, ham_mem j f⟩ = f := LinearPMap.inverse_apply_eq hk (x := ⟨f, trivial⟩) rfl
  change (T j).inverse ⟨_, ham_mem j f⟩ - _ = _
  rw [this]; rfl

/-- second part of statement 4 of K09 -/
theorem operator_unique (j : V →L[ℂ] H) (hj : DenseRange j) (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (h : ∀ u : A.domain, ∃ w : V, j w = u ∧ ∀ v, inner ℂ v w = inner ℂ (j v) (A u + u)) : A = Ham j := by
  have hle : A ≤ Ham j := by
    have key : ∀ u : A.domain, (u : H) = j (adjoint j (A u + u)) := fun u => by
      obtain ⟨w, hw, hv⟩ := h u
      have : w = adjoint j (A u + u) := by
        apply ext_inner_left ℂ; intro v; rw [hv, adjoint_inner_right]
      rw [← this, hw]
    refine ⟨fun u hu => ?_, ?_⟩
    · have := key ⟨u, hu⟩
      change u = _ at this
      rw [this]; exact ham_mem j _
    · intro x y hxy
      have e : y = ⟨_, ham_mem j (A x + x)⟩ := Subtype.ext (hxy ▸ key x)
      rw [e, ham_val j hj, ← key x]; simp
  have hd : Dense (A.domain : Set H) := hA.dense_domain
  have a2 : (Ham j).adjoint = Ham j := LinearPMap.isSelfAdjoint_def.mp (H_selfadjoint j hj)
  have a1 : A.adjoint = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hdH : Dense ((Ham j).domain : Set H) := hd.mono hle.1
  have fa : A.IsFormalAdjoint (Ham j) := by
    intro x y
    have := (LinearPMap.adjoint_isFormalAdjoint hdH)
    rw [a2] at this
    have e := this ⟨x, hle.1 x.2⟩ y
    rw [← hle.2 (x := x) (y := ⟨x, hle.1 x.2⟩) rfl] at e
    exact e
  have h2 : Ham j ≤ A := by
    have := LinearPMap.IsFormalAdjoint.le_adjoint hd fa
    rwa [a1] at this
  exact le_antisymm hle h2

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

open AbstractPhysics.QuantumPhysics.QuantumMechanics

section

open InnerProductSpace ContinuousLinearMap Topology

theorem strong_unique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : H →ₗ[ℂ] H) (ψ φ : ℝ → H)
    (D : Submodule ℂ H) (hs : ∀ x ∈ D, ∀ y ∈ D, inner ℂ (T x) y = inner ℂ x (T y))
    (h1 : ∀ t, ψ t ∈ D) (h2 : ∀ t, φ t ∈ D) (d1 : ∀ t, HasDerivAt ψ (-Complex.I • T (ψ t)) t)
    (d2 : ∀ t, HasDerivAt φ (-Complex.I • T (φ t)) t) (h0 : ψ 0 = φ 0) (t : ℝ) : ψ t = φ t := by
  have k := norm_conserved T (fun t => ψ t - φ t) D hs (fun t => D.sub_mem (h1 t) (h2 t))
    (fun t => by have := (d1 t).sub (d2 t); rw [map_sub, smul_sub]; exact this)
  have c := is_const_of_deriv_eq_zero (fun t => (k t).differentiableAt) (fun t => (k t).deriv) t 0
  simp only [h0, sub_self, inner_zero_right] at c
  exact sub_eq_zero.mp (inner_self_eq_zero.mp c)

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

open AbstractPhysics.QuantumPhysics.QuantumMechanics

section

open InnerProductSpace ContinuousLinearMap Topology

variable {V Vt H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup Vt] [InnerProductSpace ℂ Vt] [CompleteSpace Vt]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `x = R̃ f` (that is `(H̃ + 1) x = f`) exactly when `x = R g` (that is `x ∈ D(H)`, `(H + 1) x = g`)
with `g + B x = f`.  `V` carries the old form norm, `Vt` the same space with the new one. -/
theorem operator_of_sum (j : V →L[ℂ] H) (jt : Vt →L[ℂ] H) (e : Vt ≃ₗ[ℂ] V) (B : H →L[ℂ] H)
    (hj : ∀ v, j (e v) = jt v)
    (hform : ∀ v u : Vt, inner ℂ v u = inner ℂ (e v) (e u) + inner ℂ (jt v) (B (jt u)))
    (x f : H) :
    x = jt (adjoint jt f) ↔ ∃ g, x = j (adjoint j g) ∧ g + B x = f := by
  constructor
  · intro hx
    have h1 : e (adjoint jt f) = adjoint j (f - B (j (e (adjoint jt f)))) := by
      rw [← operator_of_form_plus_bounded]
      intro w
      obtain ⟨v, rfl⟩ := e.surjective w
      rw [hj, hj, ← hform, adjoint_inner_right]
    refine ⟨f - B x, ?_, by abel⟩
    rw [hx, ← hj (adjoint jt f)]
    exact congrArg j h1
  · rintro ⟨g, hx, hg⟩
    have hu : e.symm (adjoint j g) = adjoint jt f := by
      apply ext_inner_left ℂ
      intro v
      have hxt : jt (e.symm (adjoint j g)) = x := by rw [← hj, e.apply_symm_apply, hx]
      rw [hform, e.apply_symm_apply, adjoint_inner_right, adjoint_inner_right, hj, hxt, ← hg,
        inner_add_right]
    rw [← hu, ← hj, e.apply_symm_apply, hx]

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
