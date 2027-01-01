import AbstractPhysics.AbstractStructure.Statistics.Covariance
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Canonical pair model

Node of the theory: `QuantumPhysics.QuantumMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics.Fock

open AbstractPhysics.AbstractStructure.Statistics

section

set_option linter.style.show false

set_option linter.style.numericProjections false

open Polynomial ComplexConjugate MulOpposite

/-- The form `⟨p, q⟩ = Σ conj(pₙ) qₙ n!` on polynomials. -/
noncomputable def form (p q : ℂ[X]) : ℂ :=
  q.sum fun n c => conj (p.coeff n) * c * (n.factorial : ℂ)

theorem form_add_right (p q r : ℂ[X]) : form p (q + r) = form p q + form p r := by
  unfold form
  rw [sum_add_index] <;> intros <;> ring

theorem form_monomial_right (p : ℂ[X]) (m : ℕ) (c : ℂ) :
    form p (monomial m c) = conj (p.coeff m) * c * (m.factorial : ℂ) := by
  unfold form
  rw [sum_monomial_index]; ring

theorem form_zero_right (p : ℂ[X]) : form p 0 = 0 := by simp [form]

theorem form_add_left (p q r : ℂ[X]) : form (p + q) r = form p r + form q r := by
  induction r using Polynomial.induction_on' with
  | add r₁ r₂ h₁ h₂ => rw [form_add_right, form_add_right, form_add_right, h₁, h₂]; ring
  | monomial m c => simp only [form_monomial_right, coeff_add, map_add]; ring

theorem form_smul_left (c : ℂ) (p r : ℂ[X]) : form (c • p) r = conj c * form p r := by
  induction r using Polynomial.induction_on' with
  | add r₁ r₂ h₁ h₂ => rw [form_add_right, form_add_right, h₁, h₂]; ring
  | monomial m d => simp only [form_monomial_right, Polynomial.coeff_smul, smul_eq_mul, map_mul]; ring

theorem form_smul_right (c : ℂ) (p r : ℂ[X]) : form p (c • r) = c * form p r := by
  induction r using Polynomial.induction_on' with
  | add r₁ r₂ h₁ h₂ => rw [smul_add, form_add_right, form_add_right, h₁, h₂]; ring
  | monomial m d => simp only [smul_monomial, form_monomial_right, smul_eq_mul]; ring

theorem form_neg_left (p r : ℂ[X]) : form (-p) r = -form p r := by
  have := form_smul_left (-1) p r
  simpa using this

theorem form_neg_right (p r : ℂ[X]) : form p (-r) = -form p r := by
  have := form_smul_right (-1) p r
  simpa using this

theorem form_zero_left (r : ℂ[X]) : form 0 r = 0 := by
  have := form_smul_left 0 0 r
  simpa using this

/-- `⟨1, q⟩ = q₀`. -/
theorem form_one_left (q : ℂ[X]) : form 1 q = q.coeff 0 := by
  induction q using Polynomial.induction_on' with
  | add r₁ r₂ h₁ h₂ => rw [form_add_right, h₁, h₂, coeff_add]
  | monomial m c =>
    rw [form_monomial_right, coeff_one, coeff_monomial]
    rcases m with _ | m <;> simp

/-- Multiplication by `X` on the left of the form is differentiation on the right. -/
theorem form_X_mul_left (p q : ℂ[X]) : form (X * p) q = form p (derivative q) := by
  induction q using Polynomial.induction_on' with
  | add r₁ r₂ h₁ h₂ => rw [form_add_right, derivative_add, form_add_right, h₁, h₂]
  | monomial m c =>
    rw [derivative_monomial, form_monomial_right, form_monomial_right]
    rcases m with _ | m
    · simp
    · rw [coeff_X_mul, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring

/-- Differentiation on the left of the form is multiplication by `X` on the right. -/
theorem form_derivative_left (p q : ℂ[X]) : form (derivative p) q = form p (X * q) := by
  induction q using Polynomial.induction_on' with
  | add r₁ r₂ h₁ h₂ => rw [form_add_right, mul_add, form_add_right, h₁, h₂]
  | monomial m c =>
    rw [X_mul_monomial, form_monomial_right, form_monomial_right, coeff_derivative,
      Nat.factorial_succ]
    simp only [map_mul, map_add, map_one, Complex.conj_natCast]
    push_cast; ring

/-- The form is positive: `⟨u, u⟩` is real and non-negative. -/
theorem form_self (u : ℂ[X]) : 0 ≤ (form u u).re ∧ (form u u).im = 0 := by
  unfold form
  rw [Polynomial.sum_def]
  have h : ∀ n, conj (u.coeff n) * u.coeff n * (n.factorial : ℂ)
      = ((Complex.normSq (u.coeff n) * (n.factorial : ℝ) : ℝ) : ℂ) := by
    intro n
    rw [mul_comm (conj _), Complex.mul_conj]; push_cast; ring
  simp only [h]
  rw [← Complex.ofReal_sum]
  exact ⟨by
    rw [Complex.ofReal_re]
    exact Finset.sum_nonneg fun n _ => mul_nonneg (Complex.normSq_nonneg _) (by positivity),
    Complex.ofReal_im _⟩

/-- The pairs `(T, S)` of linear maps of `ℂ[X]` that are adjoint to one another for the form. -/
def adjSubring : Subring (Module.End ℂ ℂ[X] × (Module.End ℂ ℂ[X])ᵐᵒᵖ) where
  carrier := {p | (∀ u v, form (p.1 u) v = form u (p.2.unop v)) ∧
    (∀ u v, form (p.2.unop u) v = form u (p.1 v))}
  mul_mem' := by
    rintro ⟨T₁, S₁⟩ ⟨T₂, S₂⟩ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
    constructor
    · intro u v
      change form (T₁ (T₂ u)) v = form u (S₂.unop (S₁.unop v))
      rw [h₁, h₂]
    · intro u v
      change form (S₂.unop (S₁.unop u)) v = form u (T₁ (T₂ v))
      rw [h₂', h₁']
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    rintro ⟨T₁, S₁⟩ ⟨T₂, S₂⟩ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
    constructor
    · intro u v
      change form (T₁ u + T₂ u) v = form u (S₁.unop v + S₂.unop v)
      rw [form_add_left, form_add_right, h₁, h₂]
    · intro u v
      change form (S₁.unop u + S₂.unop u) v = form u (T₁ v + T₂ v)
      rw [form_add_left, form_add_right, h₁', h₂']
  zero_mem' := ⟨fun u v => by
      change form 0 v = form u 0
      rw [form_zero_left, form_zero_right], fun u v => by
      change form 0 v = form u 0
      rw [form_zero_left, form_zero_right]⟩
  neg_mem' := by
    rintro ⟨T, S⟩ ⟨h, h'⟩
    constructor
    · intro u v
      change form (-(T u)) v = form u (-(S.unop v))
      rw [form_neg_left, form_neg_right, h]
    · intro u v
      change form (-(S.unop u)) v = form u (-(T v))
      rw [form_neg_left, form_neg_right, h']

/-- The algebra of the model. -/
abbrev Alg := ↥adjSubring

instance : Star Alg := ⟨fun p => ⟨(p.1.2.unop, op p.1.1), ⟨p.2.2, p.2.1⟩⟩⟩

theorem star_fst (p : Alg) : (star p).1.1 = p.1.2.unop := rfl

theorem star_snd (p : Alg) : (star p).1.2 = op p.1.1 := rfl

instance : StarRing Alg where
  star_involutive p := Subtype.ext (Prod.ext rfl rfl)
  star_mul p q := Subtype.ext (Prod.ext rfl rfl)
  star_add p q := Subtype.ext (Prod.ext rfl rfl)

/-- The scalar `c` as the pair `(c, conj c)`. -/
noncomputable def scalar : ℂ →+* Alg where
  toFun c := ⟨(c • 1, op (conj c • 1)), ⟨fun u v => by
      change form (c • u) v = form u (conj c • v)
      rw [form_smul_left, form_smul_right], fun u v => by
      change form (conj c • u) v = form u (c • v)
      rw [form_smul_left, form_smul_right, Complex.conj_conj]⟩⟩
  map_one' := Subtype.ext (Prod.ext (by simp) (by simp))
  map_mul' c d := Subtype.ext (Prod.ext
    (by change (c * d) • (1 : Module.End ℂ ℂ[X]) = (c • 1) * (d • 1); rw [smul_mul_smul_comm, mul_one])
    (by
      change op ((conj (c * d)) • (1 : Module.End ℂ ℂ[X])) = op (conj c • 1) * op (conj d • 1)
      rw [← op_mul, smul_mul_smul_comm, mul_one, map_mul, mul_comm]))
  map_zero' := Subtype.ext (Prod.ext (by simp) (by simp))
  map_add' c d := Subtype.ext (Prod.ext
    (by change (c + d) • (1 : Module.End ℂ ℂ[X]) = c • 1 + d • 1; rw [add_smul])
    (by
      change op ((conj (c + d)) • (1 : Module.End ℂ ℂ[X])) = op (conj c • 1) + op (conj d • 1)
      rw [← op_add, map_add, add_smul]))

noncomputable instance : Algebra ℂ Alg :=
  scalar.toAlgebra' fun c p => Subtype.ext (Prod.ext
    (by
      change (c • (1 : Module.End ℂ ℂ[X])) * p.1.1 = p.1.1 * (c • 1)
      rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
    (by
      change op (conj c • (1 : Module.End ℂ ℂ[X])) * p.1.2 = p.1.2 * op (conj c • 1)
      rw [← op_unop p.1.2, ← op_mul, ← op_mul, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]))

theorem smul_fst (c : ℂ) (p : Alg) : (c • p).1.1 = c • p.1.1 := by
  rw [Algebra.smul_def]
  change (c • (1 : Module.End ℂ ℂ[X])) * p.1.1 = c • p.1.1
  rw [smul_mul_assoc, one_mul]

theorem smul_snd (c : ℂ) (p : Alg) : (c • p).1.2 = op (conj c • p.1.2.unop) := by
  rw [Algebra.smul_def]
  change op (conj c • (1 : Module.End ℂ ℂ[X])) * p.1.2 = op (conj c • p.1.2.unop)
  conv_lhs => rw [← op_unop p.1.2]
  rw [← op_mul, mul_smul_comm, mul_one]

instance : StarModule ℂ Alg where
  star_smul c p := by
    apply Subtype.ext
    apply Prod.ext
    · change ((c • p).1.2).unop = ((conj c) • star p).1.1
      rw [smul_snd, smul_fst, unop_op]; rfl
    · change op (c • p).1.1 = ((conj c) • star p).1.2
      rw [smul_snd, smul_fst, Complex.conj_conj]; rfl

/-- The functional `φ(T, S) = ⟨1, T 1⟩ = (T 1)₀`. -/
noncomputable def phi : Alg →ₗ[ℂ] ℂ where
  toFun p := (p.1.1 1).coeff 0
  map_add' p q := by
    change ((p.1.1 + q.1.1) 1).coeff 0 = _
    rw [LinearMap.add_apply, coeff_add]
  map_smul' c p := by
    change ((c • p).1.1 1).coeff 0 = c • (p.1.1 1).coeff 0
    rw [smul_fst, LinearMap.smul_apply, Polynomial.coeff_smul]

@[simp] theorem phi_apply (p : Alg) : phi p = (p.1.1 1).coeff 0 := rfl

/-- The state of the model (the vacuum). -/
noncomputable def state : State Alg where
  φ := phi
  map_one := by
    change ((1 : Module.End ℂ ℂ[X]) 1).coeff 0 = 1
    simp
  nonneg p := by
    have e : phi (star p * p) = form (p.1.1 1) (p.1.1 1) := by
      change ((p.1.2.unop * p.1.1) 1).coeff 0 = _
      rw [← form_one_left, Module.End.mul_apply, ← p.2.1]
    rw [show (phi (star p * p)) = form (p.1.1 1) (p.1.1 1) from e]
    exact (form_self _).1
  real p := by
    have e : phi (star p * p) = form (p.1.1 1) (p.1.1 1) := by
      change ((p.1.2.unop * p.1.1) 1).coeff 0 = _
      rw [← form_one_left, Module.End.mul_apply, ← p.2.1]
    rw [show (phi (star p * p)) = form (p.1.1 1) (p.1.1 1) from e]
    exact (form_self _).2

@[simp] theorem state_apply (p : Alg) : state.φ p = (p.1.1 1).coeff 0 := rfl

/-- The lowering element: differentiation, with adjoint multiplication by `X`. -/
noncomputable def a : Alg :=
  ⟨((derivative : ℂ[X] →ₗ[ℂ] ℂ[X]), op (LinearMap.mulLeft ℂ (X : ℂ[X]))),
    ⟨fun u v => form_derivative_left u v, fun u v => form_X_mul_left u v⟩⟩

theorem a_fst (u : ℂ[X]) : a.1.1 u = derivative u := rfl

theorem star_a_fst (u : ℂ[X]) : (star a).1.1 u = X * u := rfl

/-- The canonical commutation relation of the model: `a a* − a* a = 1`. -/
theorem ccr : a * star a - star a * a = 1 := by
  apply Subtype.ext
  apply Prod.ext
  · refine LinearMap.ext fun u => ?_
    change derivative (X * u) - X * derivative u = u
    rw [derivative_mul, derivative_X]; ring
  · change op (LinearMap.mulLeft ℂ (X : ℂ[X])) * op (derivative : ℂ[X] →ₗ[ℂ] ℂ[X])
      - op (derivative : ℂ[X] →ₗ[ℂ] ℂ[X]) * op (LinearMap.mulLeft ℂ (X : ℂ[X])) = 1
    rw [← op_mul, ← op_mul, ← op_sub, ← op_one]
    congr 1
    refine LinearMap.ext fun u => ?_
    change derivative (X * u) - X * derivative u = u
    rw [derivative_mul, derivative_X]; ring

/-- The first element of the canonical pair, `x = a + a*`. -/
noncomputable def x : Alg := a + star a

/-- The second element of the canonical pair, `y = −i (a − a*)`. -/
noncomputable def y : Alg := (-Complex.I) • (a - star a)

theorem x_star : star x = x := by
  rw [x, star_add, star_star, add_comm]

theorem y_star : star y = y := by
  rw [y, star_smul, star_sub, star_star]
  simp only [RCLike.star_def, map_neg, Complex.conj_I, neg_neg]
  rw [← neg_sub, smul_neg, neg_smul]

/-- A canonical pair with `κ = 2`: `[x, y] = 2i · 1`. -/
theorem canonical_pair : x * y - y * x = (Complex.I * ((2 : ℝ) : ℂ)) • (1 : Alg) := by
  have h := ccr
  rw [x, y, mul_smul_comm, smul_mul_assoc, ← smul_sub]
  have e : (a + star a) * (a - star a) - (a - star a) * (a + star a)
      = (-2 : ℂ) • (a * star a - star a * a) := by
    rw [neg_smul, two_smul]; noncomm_ring
  rw [e, h, smul_smul]
  congr 1
  push_cast; ring

/-- In the vacuum both elements of the pair have mean zero. -/
theorem state_x : state.φ x = 0 := by
  change ((a.1.1 + (star a).1.1) 1).coeff 0 = 0
  rw [LinearMap.add_apply, a_fst, star_a_fst]
  simp

/-- In the vacuum `φ(x²) = 1`. -/
theorem state_x_sq : state.φ (x * x) = 1 := by
  change (((a.1.1 + (star a).1.1) * (a.1.1 + (star a).1.1)) 1).coeff 0 = 1
  rw [Module.End.mul_apply, LinearMap.add_apply, LinearMap.add_apply, a_fst, star_a_fst,
    a_fst, star_a_fst]
  simp

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics.Fock

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics.Fock

open AbstractPhysics.AbstractStructure.Statistics

section

open Polynomial

/-- QU-X001. The number element `a* a` acts on the monomial `Xⁿ` as multiplication by `n`. -/
theorem number_monomial (n : ℕ) :
    (star a * a).1.1 (X ^ n : ℂ[X]) = (n : ℂ) • (X ^ n : ℂ[X]) := by
  change X * derivative (X ^ n : ℂ[X]) = (n : ℂ) • (X ^ n : ℂ[X])
  rw [derivative_X_pow, smul_eq_C_mul]
  rcases n with _ | k
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; simp; ring

/-- QU-X001. The mean of the number element in the vacuum is zero. -/
theorem number_vacuum : state.φ (star a * a) = 0 := by
  change ((star a * a).1.1 (1 : ℂ[X])).coeff 0 = 0
  have := number_monomial 0
  rw [pow_zero] at this
  rw [this]; simp

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics.Fock
