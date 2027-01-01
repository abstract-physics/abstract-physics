import AbstractPhysics.AbstractStructure.Statistics.GeneratingKernels
import Mathlib.Analysis.InnerProductSpace.Completion
import AbstractPhysics.AbstractStructure.Statistics.Covariance

/-!
# Hilbert space of astate

Node of the theory: `AbstractStructure.Statistics`.
-/

namespace AbstractPhysics.AbstractStructure.Statistics.State

open AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate UniformSpace

open scoped InnerProductSpace

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- The algebra as a space with the form of the state `s`: a type synonym of `A`. -/
@[nolint unusedArguments]
def Pre (_s : State A) := A

end

end AbstractPhysics.AbstractStructure.Statistics.State

namespace AbstractPhysics.AbstractStructure.Statistics.State

open AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate UniformSpace

open scoped InnerProductSpace

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

variable (s : State A)

instance : AddCommGroup s.Pre := inferInstanceAs (AddCommGroup A)

noncomputable instance : Module ℂ s.Pre := inferInstanceAs (Module ℂ A)

/-- The identity map of `A` onto the space of the state. -/
noncomputable def toPre : A ≃ₗ[ℂ] s.Pre := LinearEquiv.refl ℂ _

/-- The form `⟨x, y⟩ = φ(x* y)`. -/
noncomputable abbrev preCore : PreInnerProductSpace.Core ℂ s.Pre where
  inner x y := s.φ (star (s.toPre.symm x) * s.toPre.symm y)
  conj_inner_symm x y := s.kernel_conj _ _
  re_inner_nonneg x := s.nonneg _
  add_left x y z := by
    change s.φ (star (s.toPre.symm x + s.toPre.symm y) * s.toPre.symm z) = _
    rw [star_add, add_mul, map_add]
  smul_left x y r := by
    change s.φ (star (r • s.toPre.symm x) * s.toPre.symm y) = _
    rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul]
    rfl

noncomputable instance : SeminormedAddCommGroup s.Pre :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := s.preCore)

noncomputable instance : InnerProductSpace ℂ s.Pre := InnerProductSpace.ofCore s.preCore

theorem pre_inner (x y : A) : ⟪s.toPre x, s.toPre y⟫_ℂ = s.φ (star x * y) := rfl

/-- M4-T035. The Hilbert space of the state: the completion of the algebra for the form of
the state. -/
abbrev Hilbert := Completion s.Pre

/-- M4-T035. The map of the algebra into the Hilbert space of the state. -/
noncomputable def toHilbert : A →ₗ[ℂ] s.Hilbert where
  toFun x := ((s.toPre x : s.Pre) : Completion s.Pre)
  map_add' x y := by rw [map_add, Completion.coe_add]
  map_smul' c x := by rw [map_smul, Completion.coe_smul, RingHom.id_apply]

/-- M4-T035. The inner product of two classes is the form of the state. -/
theorem inner_toHilbert (x y : A) : ⟪s.toHilbert x, s.toHilbert y⟫_ℂ = s.φ (star x * y) := by
  change ⟪((s.toPre x : s.Pre) : Completion s.Pre), ((s.toPre y : s.Pre) : Completion s.Pre)⟫_ℂ = _
  rw [Completion.inner_coe, pre_inner]

/-- M4-T035. The state is the vector functional of `Ω = [1]`. -/
theorem mean_eq_inner (a : A) : s.φ a = ⟪s.toHilbert 1, s.toHilbert a⟫_ℂ := by
  rw [inner_toHilbert, star_one, one_mul]

/-- M4-T035. The vector `Ω = [1]` has norm one. -/
theorem norm_omega : ‖s.toHilbert 1‖ = 1 := by
  have h : ⟪s.toHilbert 1, s.toHilbert 1⟫_ℂ = 1 := by
    rw [inner_toHilbert, star_one, one_mul, s.map_one]
  have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (s.toHilbert 1)
  rw [h] at h2
  have h3 : ‖s.toHilbert 1‖ ^ 2 = 1 := by
    have h4 : ((‖s.toHilbert 1‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast; exact h2.symm
    exact Complex.ofReal_injective h4
  nlinarith [norm_nonneg (s.toHilbert 1), sq_nonneg (‖s.toHilbert 1‖ - 1)]

/-- M4-T035. The classes of the elements of the algebra are dense. -/
theorem denseRange_toHilbert : DenseRange s.toHilbert := by
  have h : DenseRange ((↑) : s.Pre → Completion s.Pre) := Completion.denseRange_coe
  exact h.comp s.toPre.surjective.denseRange (Completion.continuous_coe _)

/-- M4-T035. Left multiplication is transported to the classes: `⟨[x], [a y]⟩ = ⟨[a* x], [y]⟩`. -/
theorem inner_mul_left (a x y : A) :
    ⟪s.toHilbert x, s.toHilbert (a * y)⟫_ℂ = ⟪s.toHilbert (star a * x), s.toHilbert y⟫_ℂ := by
  rw [inner_toHilbert, inner_toHilbert, s.form_adjoint]

end

end AbstractPhysics.AbstractStructure.Statistics.State
