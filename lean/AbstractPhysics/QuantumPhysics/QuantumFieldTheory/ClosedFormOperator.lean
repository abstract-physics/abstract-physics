import Mathlib
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Closed form operator

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Filter Topology InnerProductSpace ContinuousLinearMap Finset

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem resolvent_is_form_projection (j : V →L[ℂ] H) (K : Submodule ℂ V) [K.HasOrthogonalProjection]
    (f : H) (uM : V) (hK : uM ∈ K) (h : ∀ v ∈ K, inner ℂ v uM = inner ℂ (j v) f) :
    K.starProjection (adjoint j f) = uM := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hK
  intro w hw
  have e : inner ℂ w (adjoint j f - uM) = 0 := by
    rw [inner_sub_right, adjoint_inner_right, h w hw, sub_self]
  rw [← inner_conj_symm, e, map_zero]

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open InnerProductSpace ContinuousLinearMap

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- §9.4: `q(v, Rf) + ⟨v, Rf⟩ = ⟨v, f⟩` -/
theorem form_identity (j : V →L[ℂ] H) (v : V) (f : H) :
    inner ℂ v (adjoint j f) = inner ℂ (j v) f := adjoint_inner_right j v f

theorem R_selfadjoint (j : V →L[ℂ] H) (x y : H) :
    inner ℂ (j (adjoint j x)) y = inner ℂ x (j (adjoint j y)) := by
  rw [← adjoint_inner_right, adjoint_inner_left]

theorem R_injective (j : V →L[ℂ] H) (hj : DenseRange j) (f : H) (hf : j (adjoint j f) = 0) :
    f = 0 := by
  have h0 : adjoint j f = 0 := by
    have : inner ℂ (adjoint j f) (adjoint j f) = (0 : ℂ) := by
      rw [adjoint_inner_left, hf, inner_zero_right]
    exact inner_self_eq_zero.mp this
  have h1 : ∀ v, inner ℂ (j v) f = (0 : ℂ) := fun v => by
    rw [← adjoint_inner_right, h0, inner_zero_right]
  have h2 : (fun x : H => (inner ℂ x f : ℂ)) = fun _ => 0 :=
    hj.equalizer (by fun_prop) continuous_const (funext h1)
  exact inner_self_eq_zero.mp (congrFun h2 f)

/-- A densely defined symmetric `A` with `A + 1` surjective is self-adjoint. -/
theorem selfadjoint_of_surj (A : H →ₗ.[ℂ] H) (hd : Dense (A.domain : Set H))
    (hs : ∀ x y : A.domain, inner ℂ (A x) (y : H) = inner ℂ (x : H) (A y))
    (hsurj : ∀ y : H, ∃ x : A.domain, A x + x = y) : IsSelfAdjoint A := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hle : A ≤ A.adjoint := LinearPMap.IsFormalAdjoint.le_adjoint hd (fun x y => hs x y)
  refine (LinearPMap.eq_of_le_of_domain_eq hle ?_).symm
  apply le_antisymm hle.1
  intro y hy
  obtain ⟨x, hx⟩ := hsurj (A.adjoint ⟨y, hy⟩ + y)
  have : y = x := by
    apply ext_inner_right ℂ
    intro w
    obtain ⟨z, rfl⟩ := hsurj w
    have h1 := LinearPMap.adjoint_isFormalAdjoint hd ⟨y, hy⟩ z
    have h2 := hs x z
    have h3 : inner ℂ (A x + (x : H)) (z : H) = inner ℂ (A.adjoint ⟨y, hy⟩ + y) (z : H) := by
      rw [hx]
    rw [inner_add_left, inner_add_left, h1, h2] at h3
    rw [inner_add_right, inner_add_right]
    exact h3.symm
  rw [this]; exact x.2

/-- `⟨x, R x⟩ = ‖j* x‖²`: `R` is positive. -/
theorem R_positive (j : V →L[ℂ] H) (x : H) :
    inner ℂ x (j (adjoint j x)) = ((‖adjoint j x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← adjoint_inner_left, inner_self_eq_norm_sq_to_K]
  norm_cast

/-- If the inclusion does not increase norms, `R` is a contraction. -/
theorem R_contraction (j : V →L[ℂ] H) (hj : ‖j‖ ≤ 1) (x : H) : ‖j (adjoint j x)‖ ≤ ‖x‖ := by
  have h1 : ‖j (adjoint j x)‖ ≤ ‖j‖ * ‖adjoint j x‖ := j.le_opNorm _
  have h2 : ‖adjoint j x‖ ≤ ‖adjoint j‖ * ‖x‖ := (adjoint j).le_opNorm _
  have h3 : ‖adjoint j‖ = ‖j‖ := LinearIsometryEquiv.norm_map adjoint j
  have hx : 0 ≤ ‖x‖ := norm_nonneg x
  have ha : 0 ≤ ‖adjoint j x‖ := norm_nonneg _
  have hjn : 0 ≤ ‖j‖ := norm_nonneg j
  calc ‖j (adjoint j x)‖ ≤ ‖j‖ * ‖adjoint j x‖ := h1
    _ ≤ 1 * ‖adjoint j x‖ := mul_le_mul_of_nonneg_right hj ha
    _ = ‖adjoint j x‖ := one_mul _
    _ ≤ ‖adjoint j‖ * ‖x‖ := h2
    _ = ‖j‖ * ‖x‖ := by rw [h3]
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hj hx
    _ = ‖x‖ := one_mul _

/-- On a vector `R f` of its domain the operator `H = R⁻¹ − 1` has the value `f − R f`, and
`⟨R f, f − R f⟩ = ‖j* f‖² − ‖j j* f‖² ≥ 0` when the inclusion does not increase norms. -/
theorem H_nonneg (j : V →L[ℂ] H) (hj : ‖j‖ ≤ 1) (f : H) :
    0 ≤ ‖adjoint j f‖ ^ 2 - ‖j (adjoint j f)‖ ^ 2 := by
  have h1 : ‖j (adjoint j f)‖ ≤ ‖j‖ * ‖adjoint j f‖ := j.le_opNorm _
  have ha : 0 ≤ ‖adjoint j f‖ := norm_nonneg _
  have h2 : ‖j (adjoint j f)‖ ≤ ‖adjoint j f‖ := by
    calc ‖j (adjoint j f)‖ ≤ ‖j‖ * ‖adjoint j f‖ := h1
      _ ≤ 1 * ‖adjoint j f‖ := mul_le_mul_of_nonneg_right hj ha
      _ = ‖adjoint j f‖ := one_mul _
  have h0 : 0 ≤ ‖j (adjoint j f)‖ := norm_nonneg _
  nlinarith

noncomputable def T (j : V →L[ℂ] H) : H →ₗ.[ℂ] H :=
  ((j ∘L adjoint j : H →L[ℂ] H) : H →ₗ[ℂ] H).toPMap ⊤

/-- `H = R⁻¹ − 1` with domain `ran R`, `R = j j*`. -/
noncomputable def Ham (j : V →L[ℂ] H) : H →ₗ.[ℂ] H where
  domain := (T j).inverse.domain
  toFun := (T j).inverse.toFun - (T j).inverse.domain.subtype

theorem H_selfadjoint (j : V →L[ℂ] H) (hj : DenseRange j) : IsSelfAdjoint (Ham j) := by
  have hk : (T j).ker = ⊥ := by
    rw [LinearPMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (R_injective j hj x hx)
  have hdom : ∀ f, j (adjoint j f) ∈ (Ham j).domain := fun f => by
    change _ ∈ (T j).inverse.domain
    rw [LinearPMap.inverse_domain]; exact ⟨⟨f, trivial⟩, rfl⟩
  have hval : ∀ f, Ham j ⟨_, hdom f⟩ = f - j (adjoint j f) := fun f => by
    have : (T j).inverse ⟨_, hdom f⟩ = f :=
      LinearPMap.inverse_apply_eq hk (x := ⟨f, trivial⟩) rfl
    change (T j).inverse ⟨_, hdom f⟩ - _ = _
    rw [this]; rfl
  have key : ∀ x : (Ham j).domain, ∃ f, x = ⟨_, hdom f⟩ := by
    intro x
    have hx : (x : H) ∈ (T j).toFun.range := by
      have := x.2
      change _ ∈ (T j).inverse.domain at this
      rwa [LinearPMap.inverse_domain] at this
    obtain ⟨f, hf⟩ := hx
    exact ⟨f, Subtype.ext hf.symm⟩
  apply selfadjoint_of_surj
  · apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro g hg
    apply R_injective j hj
    have h := (Submodule.mem_orthogonal _ _).mp hg _ (hdom (j (adjoint j g)))
    rw [R_selfadjoint] at h
    exact inner_self_eq_zero.mp (h : inner ℂ (j (adjoint j g)) (j (adjoint j g)) = (0 : ℂ))
  · intro x y
    obtain ⟨f, rfl⟩ := key x
    obtain ⟨g, rfl⟩ := key y
    rw [hval, hval, inner_sub_left, inner_sub_right, R_selfadjoint]
    simp only [R_selfadjoint]
  · intro y
    exact ⟨⟨_, hdom y⟩, by rw [hval]; simp⟩

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Finset

open scoped ENNReal

/-- 9.12: the border integral is a logarithm -/
theorem border_integral_log (M : ℝ) (hM : 1 ≤ M) (c : ℝ) : ∫ u in (1:ℝ)..M, u ^ (c - 1 - c) = Real.log M := by
  have : ∀ u : ℝ, u ^ (c - 1 - c) = u⁻¹ := fun u => by
    rw [show c - 1 - c = (-1:ℝ) by ring, Real.rpow_neg_one]
  simp_rw [this]; rw [integral_inv_of_pos one_pos (by linarith)]; simp

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
