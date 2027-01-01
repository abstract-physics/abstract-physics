import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

/-!
# Quadratic generation

Node of the theory: `AbstractStructure.CoreForms`.
-/

namespace AbstractPhysics.AbstractStructure.CoreForms

section

variable {k A V : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]

/-- M1-D004. The residual of the linear–quadratic form: `F(X) = L(X) + R(X²) − K`. -/
def residual (L R : A →ₗ[k] V) (K : V) (X : A) : V := L X + R (X * X) - K

/-- M3-T005. Exact variation: for a scalar `ε` (central, acting through the algebra),
`F(X + εY) = F(X) + ε[L(Y) + R(XY + YX)] + ε² R(Y²)`. `X` and `Y` need not commute. -/
theorem residual_variation (L R : A →ₗ[k] V) (K : V) (X Y : A) (ε : k) :
    residual L R K (X + ε • Y)
      = residual L R K X + ε • (L Y + R (X * Y + Y * X)) + (ε * ε) • R (Y * Y) := by
  have hsq : (X + ε • Y) * (X + ε • Y) = X * X + ε • (X * Y + Y * X) + (ε * ε) • (Y * Y) := by
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    abel
  simp only [residual, hsq, map_add, map_smul, smul_add]
  abel

/-- M3-T010, first assertion. With `L = R = 0` and `K = 0` every `X` is a solution. -/
theorem residual_zero_maps (X : A) : residual (0 : A →ₗ[k] V) 0 0 X = 0 := by
  simp [residual]

/-- M3-T010, second assertion. Any `X` solves the equation whose source is defined from it. -/
theorem residual_source_from_solution (L R : A →ₗ[k] V) (X : A) :
    residual L R (L X + R (X * X)) X = 0 := by
  simp [residual]

/-- M3-T001. Differential realization: with `L = D` and `R = Id`, the equation
`F(B) = 0` reads `D B + B² = K_D`. -/
theorem residual_differential {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (D : A →ₗ[k] A) (KD B : A) :
    residual D LinearMap.id KD B = 0 ↔ D B + B * B = KD := by
  simp [residual, sub_eq_zero]

/-- M3-T002. Integral realization: with `L = Id − E` and `R = P`, the equation
`F(X) = 0` reads `X − E(X) + P(X²) = K_P`. -/
theorem residual_integral {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    (E P : A →ₗ[k] A) (KP X : A) :
    residual (LinearMap.id - E) P KP X = 0 ↔ X - E X + P (X * X) = KP := by
  simp [residual, sub_eq_zero]

end

end AbstractPhysics.AbstractStructure.CoreForms

namespace AbstractPhysics.AbstractStructure.CoreForms

section

variable {A : Type*} [Ring A]

/-- The inverse rule: `D(G⁻¹) = −G⁻¹ (DG) G⁻¹`, for a two-sided inverse `Gi` of `G`. -/
theorem deriv_inverse (D : A →+ A) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (G Gi : A) (h1 : G * Gi = 1) (h2 : Gi * G = 1) : D Gi = -(Gi * D G * Gi) := by
  have hone : D (1 : A) = 0 := by
    have h := hD 1 1
    simp only [mul_one, one_mul] at h
    have : D 1 + D 1 = D 1 + 0 := by rw [add_zero]; exact h.symm
    exact add_left_cancel this
  have h := hD G Gi
  rw [h1, hone] at h
  -- 0 = DG * Gi + G * D Gi
  have h3 : G * D Gi = -(D G * Gi) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h.symm
  calc D Gi = (Gi * G) * D Gi := by rw [h2, one_mul]
    _ = Gi * (G * D Gi) := by rw [mul_assoc]
    _ = Gi * (-(D G * Gi)) := by rw [h3]
    _ = -(Gi * D G * Gi) := by rw [mul_neg, mul_assoc]

/-- M3-T009. Logarithmic derivative. With `B = (DG) G⁻¹`:
`D B + B² = (D² G) G⁻¹`. -/
theorem log_derivative (D : A →+ A) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (G Gi : A) (h1 : G * Gi = 1) (h2 : Gi * G = 1) :
    D (D G * Gi) + (D G * Gi) * (D G * Gi) = D (D G) * Gi := by
  rw [hD, deriv_inverse D hD G Gi h1 h2]
  simp only [mul_neg, mul_assoc]
  abel

/-- First half of M3-T011 (no inverse needed): `DG = BG ⇒ D²G = (DB + B²) G`. -/
theorem second_derivative_of_first_order (D : A →+ A)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (G B : A) (h : D G = B * G) :
    D (D G) = (D B + B * B) * G := by
  rw [h, hD, h, add_mul, mul_assoc]

/-- M3-T011. Given an invertible `G` with `DG = BG`:
`D B + B² = K  ↔  D² G = K G`. -/
theorem riccati_iff_second_order (D : A →+ A) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (G Gi B K : A) (h1 : G * Gi = 1) (h : D G = B * G) :
    D B + B * B = K ↔ D (D G) = K * G := by
  rw [second_derivative_of_first_order D hD G B h]
  constructor
  · intro hK; rw [hK]
  · intro hK
    calc D B + B * B = (D B + B * B) * (G * Gi) := by rw [h1, mul_one]
      _ = ((D B + B * B) * G) * Gi := by rw [mul_assoc]
      _ = (K * G) * Gi := by rw [hK]
      _ = K := by rw [mul_assoc, h1, mul_one]

end

end AbstractPhysics.AbstractStructure.CoreForms

namespace AbstractPhysics.AbstractStructure.CoreForms

section

variable {A Mod : Type*} [Ring A] [AddCommGroup Mod] [Module A Mod]

/-- M3-T012. Let `∇` be an additive map on a left `A`-module with
`∇(a • G) = D(a) • G + a • ∇G`. If `∇G = B • G` then `∇²G = (DB + B²) • G`.
No inverse of `G` is required. -/
theorem bridge (D : A → A) (nabla : Mod →+ Mod)
    (hN : ∀ (a : A) (G : Mod), nabla (a • G) = D a • G + a • nabla G)
    (B : A) (G : Mod) (h : nabla G = B • G) :
    nabla (nabla G) = (D B + B * B) • G := by
  rw [h, hN, h, add_smul, mul_smul]

/-- M3-T012, with the source: if moreover `DB + B² = K` then `∇²G = K • G`. -/
theorem bridge_source (D : A → A) (nabla : Mod →+ Mod)
    (hN : ∀ (a : A) (G : Mod), nabla (a • G) = D a • G + a • nabla G)
    (B K : A) (G : Mod) (h : nabla G = B • G) (hK : D B + B * B = K) :
    nabla (nabla G) = K • G := by
  rw [bridge D nabla hN B G h, hK]

end

end AbstractPhysics.AbstractStructure.CoreForms

namespace AbstractPhysics.AbstractStructure.CoreForms

section

variable {A : Type*} [Ring A]

/-- M3-T003. Let `D`, `E`, `P` be additive maps with `D ∘ P = id` and `P ∘ D = id − E`.
Then for one and the same element `B`:
`DB + B² = K_D  ↔  B − E(B) + P(B²) = P(K_D)`. -/
theorem differential_iff_integral (D E P : A →+ A)
    (hDP : ∀ a, D (P a) = a) (hPD : ∀ a, P (D a) = a - E a) (B KD : A) :
    D B + B * B = KD ↔ B - E B + P (B * B) = P KD := by
  have hDE : ∀ a, D (E a) = 0 := by
    intro a
    have h := congrArg D (hPD a)
    rw [hDP, map_sub] at h
    -- D a = D a - D (E a)
    have : D a - D (E a) = D a - 0 := by rw [sub_zero]; exact h.symm
    exact sub_right_injective this
  constructor
  · intro h
    rw [← h, map_add, hPD]
  · intro h
    have h' := congrArg D h
    rw [map_add, map_sub, hDE, sub_zero, hDP, hDP] at h'
    exact h'

/-- The two identities used: `D ∘ E = 0` and `E ∘ P = 0`. -/
theorem E_comp_P_eq_zero (D E P : A →+ A)
    (hDP : ∀ a, D (P a) = a) (hPD : ∀ a, P (D a) = a - E a) (a : A) : E (P a) = 0 := by
  have h := hPD (P a)
  rw [hDP] at h
  -- P a = P a - E (P a)
  have : P a - E (P a) = P a - 0 := by rw [sub_zero]; exact h.symm
  exact sub_right_injective this

/-- M3-T004 (ii). The transported product `U ⋆ V = P(DU · DV)` is associative
(for all `U`, `V`, `W`, since `D ∘ P = id`). -/
theorem transported_product_assoc (D P : A →+ A) (hDP : ∀ a, D (P a) = a) (U V W : A) :
    P (D (P (D U * D V)) * D W) = P (D U * D (P (D V * D W))) := by
  rw [hDP, hDP, mul_assoc]

end

end AbstractPhysics.AbstractStructure.CoreForms

namespace AbstractPhysics.AbstractStructure.CoreForms

section

open Polynomial in
/-- M3-X001. In `ℝ[x]` with `D = d/dx`: `B = 1`, `K = 1` satisfy `DB + B² = K`,
and no unit `G` satisfies `DG = B G`. -/
theorem polynomial_no_lift :
    derivative (1 : ℝ[X]) + 1 * 1 = 1 ∧ ¬ ∃ G : ℝ[X], IsUnit G ∧ derivative G = 1 * G := by
  refine ⟨by simp, ?_⟩
  rintro ⟨G, hU, hG⟩
  rw [one_mul] at hG
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hU
  rw [derivative_C] at hG
  have : c = 0 := by simpa using (C_eq_zero.1 hG.symm)
  exact hc.ne_zero this

open Polynomial in
/-- M3-X002. In `ℝ[x]` with `∇ = D = d/dx`: `B = 0`, `K = 0`, `G = x`. Then
`DB + B² = K` and `D²G = K G`, while `DG ≠ B G`. -/
theorem no_converse :
    derivative (0 : ℝ[X]) + 0 * 0 = 0 ∧ derivative (derivative (X : ℝ[X])) = 0 * X
      ∧ derivative (X : ℝ[X]) ≠ 0 * X := by
  refine ⟨by simp, by simp, ?_⟩
  simp

end

end AbstractPhysics.AbstractStructure.CoreForms
