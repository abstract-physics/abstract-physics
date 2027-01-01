import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Covariance

Node of the theory: `AbstractStructure.Statistics`.
-/

namespace AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- M4-D001. A state: a linear functional with `φ(1) = 1` and `φ(X*X) ≥ 0`
(real and non-negative). -/
structure State (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] where
  φ : A →ₗ[ℂ] ℂ
  map_one : φ 1 = 1
  nonneg : ∀ X : A, 0 ≤ (φ (star X * X)).re
  real : ∀ X : A, (φ (star X * X)).im = 0

end

end AbstractPhysics.AbstractStructure.Statistics

namespace AbstractPhysics.AbstractStructure.Statistics.State

open AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

variable (s : State A)

/-- M4-T001. A state is Hermitian. -/
theorem map_star (X : A) : s.φ (star X) = conj (s.φ X) := by
  have h1 := s.real (X + 1)
  have h2 := s.real (X + Complex.I • (1 : A))
  have e1 : star (X + 1) * (X + 1) = star X * X + star X + X + 1 := by
    simp [mul_add, add_mul]; abel
  have e2 : star (X + Complex.I • (1 : A)) * (X + Complex.I • (1 : A))
      = star X * X + Complex.I • star X - Complex.I • X + 1 := by
    have hs : star (X + Complex.I • (1 : A)) = star X - Complex.I • (1 : A) := by
      simp [star_add, star_smul, sub_eq_add_neg]
    rw [hs]
    simp only [sub_mul, mul_add, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    match_scalars <;> simp [pow_two]
  rw [e1] at h1
  rw [e2] at h2
  simp only [map_add, map_sub, map_smul, s.map_one, Complex.add_im, Complex.sub_im,
    Complex.one_im, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, add_zero, s.real X] at h1 h2
  apply Complex.ext
  · simp only [Complex.conj_re]; linarith
  · simp only [Complex.conj_im]; linarith

/-- The sesquilinear form `⟨X, Y⟩ = φ(X* Y)` as a pre-inner-product. -/
@[reducible] def core : PreInnerProductSpace.Core ℂ A where
  inner X Y := s.φ (star X * Y)
  conj_inner_symm X Y := by
    change conj (s.φ (star Y * X)) = s.φ (star X * Y)
    rw [← s.map_star, star_mul, star_star]
  re_inner_nonneg X := s.nonneg X
  add_left X Y Z := by
    change s.φ (star (X + Y) * Z) = s.φ (star X * Z) + s.φ (star Y * Z)
    rw [star_add, add_mul, map_add]
  smul_left X Y r := by
    change s.φ (star (r • X) * Y) = conj r * s.φ (star X * Y)
    rw [star_smul, smul_mul_assoc, map_smul, smul_eq_mul]; rfl

/-- Cauchy–Schwarz for the form of the state: `|φ(X*Y)|² ≤ φ(X*X) φ(Y*Y)`. -/
theorem cauchy_schwarz (X Y : A) :
    Complex.normSq (s.φ (star X * Y)) ≤ (s.φ (star X * X)).re * (s.φ (star Y * Y)).re := by
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ A _ _ _ s.core X Y
  have hsymm : ‖s.φ (star Y * X)‖ = ‖s.φ (star X * Y)‖ := by
    have := s.core.conj_inner_symm X Y
    change conj (s.φ (star Y * X)) = s.φ (star X * Y) at this
    rw [← this, RCLike.norm_conj]
  change ‖s.φ (star X * Y)‖ * ‖s.φ (star Y * X)‖ ≤ _ at h
  rw [hsymm] at h
  rw [Complex.normSq_eq_norm_sq, sq]
  exact h

/-- M4-D001. Centring as a linear map: `X_c = X − φ(X) 1`. -/
def centre : A →ₗ[ℂ] A := LinearMap.id - s.φ.smulRight (1 : A)

theorem centre_apply (X : A) : s.centre X = X - s.φ X • (1 : A) := rfl

/-- The centred element has vanishing expectation. -/
theorem map_centre (X : A) : s.φ (s.centre X) = 0 := by
  simp [centre_apply, s.map_one]

/-- M4-D001. The covariance `Γ(X, Y) = φ(X_c* Y_c)`. -/
def cov (X Y : A) : ℂ := s.φ (star (s.centre X) * s.centre Y)

/-- `Γ(X, Y) = φ(X* Y) − conj φ(X) · φ(Y)`. -/
theorem cov_eq (X Y : A) : s.cov X Y = s.φ (star X * Y) - conj (s.φ X) * s.φ Y := by
  simp only [cov, centre_apply, star_sub, star_smul, star_one, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, mul_one, one_mul, map_sub, map_smul, smul_eq_mul, s.map_one, s.map_star,
    Complex.star_def]
  ring

/-- Conjugate symmetry of the covariance. -/
theorem cov_conj (X Y : A) : conj (s.cov X Y) = s.cov Y X := by
  have := s.core.conj_inner_symm (s.centre Y) (s.centre X)
  exact this

/-- M4-T002. `Γ(X, X)` is real and non-negative. -/
theorem cov_self_nonneg (X : A) : 0 ≤ (s.cov X X).re := s.nonneg _

theorem cov_self_im (X : A) : (s.cov X X).im = 0 := s.real _

/-- M4-T002. Centred quadratic decomposition: `φ(X*X) = |φ(X)|² + Γ(X,X)`. -/
theorem quadratic_decomposition (X : A) :
    (s.φ (star X * X)).re = Complex.normSq (s.φ X) + (s.cov X X).re := by
  rw [cov_eq]
  simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

/-- M4-T003. Cauchy–Schwarz for the covariance: `|Γ(X,Y)|² ≤ Γ(X,X) Γ(Y,Y)`. -/
theorem cov_cauchy_schwarz (X Y : A) :
    Complex.normSq (s.cov X Y) ≤ (s.cov X X).re * (s.cov Y Y).re :=
  s.cauchy_schwarz _ _

/-- M4-T004. For self-adjoint `X`, `Y`: `Γ(X,Y) − Γ(Y,X) = φ([X,Y])`. -/
theorem cov_sub_cov_swap (X Y : A) (hX : star X = X) (hY : star Y = Y) :
    s.cov X Y - s.cov Y X = s.φ (X * Y - Y * X) := by
  rw [cov_eq, cov_eq, hX, hY, map_sub]
  have hx : conj (s.φ X) = s.φ X := by rw [← s.map_star, hX]
  have hy : conj (s.φ Y) = s.φ Y := by rw [← s.map_star, hY]
  rw [hx, hy]; ring

/-- M4-T004. For self-adjoint `X`, `Y`: `Im Γ(X,Y) = φ([X,Y]) / (2i)`, that is,
`φ([X,Y]) = 2i · Im Γ(X,Y)`. -/
theorem map_commutator (X Y : A) (hX : star X = X) (hY : star Y = Y) :
    s.φ (X * Y - Y * X) = 2 * Complex.I * ((s.cov X Y).im : ℂ) := by
  rw [← s.cov_sub_cov_swap X Y hX hY, ← s.cov_conj X Y]
  apply Complex.ext <;> simp
  ring

/-- M4-T004. Robertson–Schrödinger inequality:
`Γ(X,X) Γ(Y,Y) ≥ (Re Γ(X,Y))² + ¼ |φ([X,Y])|²` for self-adjoint `X`, `Y`. -/
theorem robertson_schrodinger (X Y : A) (hX : star X = X) (hY : star Y = Y) :
    (s.cov X Y).re ^ 2 + (1 / 4) * Complex.normSq (s.φ (X * Y - Y * X))
      ≤ (s.cov X X).re * (s.cov Y Y).re := by
  have h := s.cov_cauchy_schwarz X Y
  rw [s.map_commutator X Y hX hY]
  have : Complex.normSq (2 * Complex.I * ((s.cov X Y).im : ℂ)) = 4 * (s.cov X Y).im ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [this]
  rw [Complex.normSq_apply] at h
  nlinarith [h]

/-- M4-T004. Canonical pair: if `[X, Y] = iκ·1` with `κ` real, then
`Γ(X,X) Γ(Y,Y) ≥ κ²/4`. -/
theorem canonical_uncertainty (X Y : A) (hX : star X = X) (hY : star Y = Y) (κ : ℝ)
    (h : X * Y - Y * X = (Complex.I * (κ : ℂ)) • (1 : A)) :
    κ ^ 2 / 4 ≤ (s.cov X X).re * (s.cov Y Y).re := by
  have hrs := s.robertson_schrodinger X Y hX hY
  rw [h, map_smul, s.map_one, smul_eq_mul, mul_one] at hrs
  have : Complex.normSq (Complex.I * (κ : ℂ)) = κ ^ 2 := by
    simp [Complex.normSq_apply]; ring
  rw [this] at hrs
  nlinarith [sq_nonneg (s.cov X Y).re]

end

end AbstractPhysics.AbstractStructure.Statistics.State
