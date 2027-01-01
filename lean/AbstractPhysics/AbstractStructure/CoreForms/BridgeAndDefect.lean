import Mathlib
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Bridge and defect

Node of the theory: `AbstractStructure.CoreForms`.
-/

namespace AbstractPhysics.AbstractStructure.CoreForms

section

open MeasureTheory

theorem defect_vanishes_diff (Y X : ℝ → ℝ) (t₀ : ℝ) (hX : Continuous X)
    (hY : ∀ t, HasDerivAt Y (-(X t) * Y t) t) (h0 : Y t₀ = 0) (t : ℝ) : Y t = 0 := by
  have hA : ∀ t, HasDerivAt (fun s => ∫ r in (0:ℝ)..s, X r) (X t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hX.intervalIntegrable _ _)
      (hX.stronglyMeasurableAtFilter _ _) hX.continuousAt
  have hd : ∀ x, HasDerivAt (fun s => Real.exp (∫ r in (0:ℝ)..s, X r) * Y s) 0 x := by
    intro x
    have h := ((hA x).exp).mul (hY x)
    convert h using 1; ring
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t t₀
  simp only [h0, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'

theorem bridge_alg {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (G X : ℝ → A) (X' : A) (t : ℝ)
    (hG : HasDerivAt G (X t * G t) t) (hX : HasDerivAt X X' t) :
    HasDerivAt (fun x => X x * G x) ((X' + X t ^ 2) * G t) t := by
  have h := hX.mul hG
  convert h using 1; noncomm_ring

theorem defect_alg {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] (G G₁ X : ℝ → A) (X' : A) (t : ℝ)
    (hG : HasDerivAt G (G₁ t) t) (hG₁ : HasDerivAt G₁ ((X' + X t ^ 2) * G t) t) (hX : HasDerivAt X X' t) :
    HasDerivAt (fun x => G₁ x - X x * G x) (-(X t) * (G₁ t - X t * G t)) t := by
  have h := hG₁.sub (hX.mul hG)
  convert h using 1; noncomm_ring

/-- 2.3 with two spaces of actions and a parameter space. -/
theorem tangent_parts_general {A B Λ Z K : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup K] [NormedSpace ℝ K]
    (P : Λ × Z → K) (E : Λ × (A × B) → Z) (l : ℝ → Λ) (a : ℝ → A) (b : ℝ → B)
    (l' : Λ) (a' : A) (b' : B) (t : ℝ) (P' : Λ × Z →L[ℝ] K) (E' : Λ × (A × B) →L[ℝ] Z)
    (hl : HasDerivAt l l' t) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hE : HasFDerivAt E E' (l t, (a t, b t))) (hP : HasFDerivAt P P' (l t, E (l t, (a t, b t))))
    (h0 : ∀ᶠ s in nhds t, P (l s, E (l s, (a s, b s))) = 0) :
    0 = P' (0, E' (0, (a', 0)) + E' (0, (0, b')) + E' (l', 0)) + P' (l', 0) := by
  have h1 := hE.comp_hasDerivAt t (hl.prodMk (ha.prodMk hb))
  have h2 := hP.comp_hasDerivAt t (hl.prodMk h1)
  have h3 : HasDerivAt (fun s => P (l s, E (l s, (a s, b s)))) 0 t :=
    (hasDerivAt_const t (0 : K)).congr_of_eventuallyEq h0
  have := h3.unique h2
  rw [this, ← map_add, ← map_add, ← map_add]
  simp

end

end AbstractPhysics.AbstractStructure.CoreForms

namespace AbstractPhysics.AbstractStructure.CoreForms

section

theorem structured_zero (t : ℝ) :
    ((t - t, t + t) : ℝ × ℝ).1 = 0 ∧ HasDerivAt (fun x : ℝ => ((x - x, x + x) : ℝ × ℝ).2) 2 t := by
  constructor
  · simp
  · have h1 : HasDerivAt (fun x : ℝ => 2 * x) (2 * 1) t := (hasDerivAt_id t).const_mul 2
    have e : (fun x : ℝ => ((x - x, x + x) : ℝ × ℝ).2) = fun x : ℝ => 2 * x := by
      funext x; ring
    rw [e]; simpa using h1

theorem compatible_tangent (F : ℝ → ℝ) (D t : ℝ) (h0 : ∀ x, F x = 0) (hD : HasDerivAt F D t) : D = 0 := by
  have hc : HasDerivAt F 0 t := by
    have : F = fun _ => (0 : ℝ) := funext h0
    rw [this]; exact hasDerivAt_const t 0
  exact hD.unique hc

theorem bridge_product_rule (G X : ℝ → ℝ) (X' t : ℝ) (hG : HasDerivAt G (X t * G t) t)
    (hX : HasDerivAt X X' t) : HasDerivAt (fun x => X x * G x) ((X' + X t ^ 2) * G t) t := by
  have h := hX.mul hG
  convert h using 1; ring

theorem defect_equation (G G₁ X : ℝ → ℝ) (X' G₂ t : ℝ) (hG : HasDerivAt G (G₁ t) t)
    (hG₁ : HasDerivAt G₁ G₂ t) (hX : HasDerivAt X X' t) (h2 : G₂ = (X' + X t ^ 2) * G t) :
    HasDerivAt (fun x => G₁ x - X x * G x) (-(X t) * (G₁ t - X t * G t)) t := by
  have h := hG₁.sub (hX.mul hG)
  convert h using 1
  rw [h2]; ring

theorem defect_vanishes (Y X A : ℝ → ℝ) (t₀ : ℝ) (hY : ∀ t, HasDerivAt Y (-(X t) * Y t) t)
    (hA : ∀ t, HasDerivAt A (X t) t) (h0 : Y t₀ = 0) (t : ℝ) : Y t = 0 := by
  have hd : ∀ x, HasDerivAt (fun s => Real.exp (A s) * Y s) 0 x := by
    intro x
    have h := ((hA x).exp).mul (hY x)
    convert h using 1; ring
  have hconst : ∀ x y, Real.exp (A x) * Y x = Real.exp (A y) * Y y :=
    is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv)
  have h := hconst t t₀
  rw [h0, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (Real.exp_pos _).ne'

theorem second_order_extra_solution :
    ∃ G G₁ : ℝ → ℝ, (∀ t, HasDerivAt G (G₁ t) t) ∧ (∀ t, HasDerivAt G₁ ((0 + (0 : ℝ) ^ 2) * G t) t)
      ∧ ∃ t, G₁ t ≠ 0 * G t :=
  ⟨fun t => t, fun _ => 1, fun t => hasDerivAt_id t,
    fun t => by simpa using hasDerivAt_const t (1 : ℝ), ⟨0, by norm_num⟩⟩

theorem reduced_evolution_iff {S D : Type*} (P : S → D) (U : S → S) :
    (∃ V : D → D, ∀ g, V (P g) = P (U g)) ↔ ∀ g₁ g₂, P g₁ = P g₂ → P (U g₁) = P (U g₂) := by
  constructor
  · rintro ⟨V, hV⟩ g₁ g₂ h
    rw [← hV g₁, ← hV g₂, h]
  · intro h
    classical
    refine ⟨fun d => if hd : ∃ g, P g = d then P (U hd.choose) else d, ?_⟩
    intro g
    have hd : ∃ g', P g' = P g := ⟨g, rfl⟩
    simp only [hd, dite_true]
    exact h _ _ hd.choose_spec

open TensorProduct in
theorem additive_generator_on_product {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (Q₁ : V →ₗ[ℂ] V) (Q₂ : W →ₗ[ℂ] W) (u : V) (v : W) (q₁ q₂ : ℂ)
    (h1 : Q₁ u = q₁ • u) (h2 : Q₂ v = q₂ • v) :
    ((TensorProduct.map Q₁ LinearMap.id + TensorProduct.map LinearMap.id Q₂ :
        V ⊗[ℂ] W →ₗ[ℂ] V ⊗[ℂ] W)) (u ⊗ₜ[ℂ] v) = (q₁ + q₂) • (u ⊗ₜ[ℂ] v) := by
  rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.id_apply, h1, h2, TensorProduct.tmul_smul, add_smul]
  simp only [TensorProduct.smul_tmul']

end

end AbstractPhysics.AbstractStructure.CoreForms

namespace AbstractPhysics.AbstractStructure.CoreForms

section

open MeasureTheory

/-- 2.6 in the theory's sense: the second derivative itself. -/
theorem bridge_second (G X : ℝ → ℝ) (X' t : ℝ) (hG : ∀ x, HasDerivAt G (X x * G x) x)
    (hX : HasDerivAt X X' t) : HasDerivAt (deriv G) ((X' + X t ^ 2) * G t) t := by
  have e : deriv G = fun x => X x * G x := funext fun x => (hG x).deriv
  rw [e]; exact bridge_product_rule G X X' t (hG t) hX

/-- 2.7 in one statement, from the second-order equation. -/
theorem converse_full (G X A : ℝ → ℝ) (X' : ℝ → ℝ) (t₀ : ℝ)
    (hG : Differentiable ℝ G)
    (hG2 : ∀ t, HasDerivAt (deriv G) ((X' t + X t ^ 2) * G t) t)
    (hX : ∀ t, HasDerivAt X (X' t) t) (hA : ∀ t, HasDerivAt A (X t) t)
    (h0 : deriv G t₀ = X t₀ * G t₀) (t : ℝ) : deriv G t = X t * G t := by
  have := defect_vanishes (fun x => deriv G x - X x * G x) X A t₀
    (fun s => defect_equation G (deriv G) X (X' s) _ s (hG s).hasDerivAt (hG2 s) (hX s) rfl)
    hA (by simp [h0]) t
  linarith

end

end AbstractPhysics.AbstractStructure.CoreForms

namespace AbstractPhysics.AbstractStructure.CoreForms

section

open Finset

theorem core_forms_for_bounded_generator {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (X G₀ : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * G₀) (X * (NormedSpace.exp (t • X) * G₀)) t
    ∧ HasDerivAt (fun s : ℝ => X * (NormedSpace.exp (s • X) * G₀)) (X * X * (NormedSpace.exp (t • X) * G₀)) t := by
  have e := hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) * G₀) (X * NormedSpace.exp (t • X) * G₀) t :=
    e.mul_const G₀
  constructor
  · simpa [mul_assoc] using h1
  · have h2 := h1.const_mul X
    simpa [mul_assoc] using h2

end

end AbstractPhysics.AbstractStructure.CoreForms

namespace AbstractPhysics.AbstractStructure.CoreForms

section

open MeasureTheory Finset

open scoped ENNReal

/-- 5.12: differentiation and any X on a domain D are distinct actions on histories -/
theorem distinct_actions {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (X : H →ₗ.[ℂ] H)
    (x : X.domain) (hx : (x:H) ≠ 0) :
    ∃ c : ℝ → X.domain, HasDerivAt (fun t => (c t : H)) (x:H) 0 ∧ X (c 0) ≠ (x:H) := by
  refine ⟨fun t => (t:ℂ) • x, ?_, ?_⟩
  · have := ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).smul_const (x:H))
    simpa using this
  · simpa using hx.symm

/-- 2.3: the tangent equation with its two parts, normed spaces -/
theorem compatible_tangent_parts {A Z K : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (P : ℝ × Z → K) (E : ℝ × (A × A) → Z) (l : ℝ → ℝ) (a b : ℝ → A)
    (l' : ℝ) (a' b' : A) (t : ℝ) (P' : ℝ × Z →L[ℝ] K) (E' : ℝ × (A × A) →L[ℝ] Z)
    (hl : HasDerivAt l l' t) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hE : HasFDerivAt E E' (l t, (a t, b t))) (hP : HasFDerivAt P P' (l t, E (l t, (a t, b t))))
    (h0 : ∀ s, P (l s, E (l s, (a s, b s))) = 0) :
    0 = P' (0, E' (0, (a', 0)) + E' (0, (0, b')) + E' (l', 0)) + P' (l', 0) := by
  have h1 := hE.comp_hasDerivAt t (hl.prodMk (ha.prodMk hb))
  have h2 := hP.comp_hasDerivAt t (hl.prodMk h1)
  have h3 : HasDerivAt (fun s => P (l s, E (l s, (a s, b s)))) 0 t := by simp_rw [h0]; exact hasDerivAt_const t _
  have := h3.unique h2
  rw [this, ← map_add, ← map_add, ← map_add]
  simp

end

end AbstractPhysics.AbstractStructure.CoreForms

namespace AbstractPhysics.AbstractStructure.CoreForms

section

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- **Equality and the zero action.** Two linear actions agree on an object exactly when their
difference agrees on it with the zero action. -/
theorem agree_iff_difference_eq_zero_action (A B : M →ₗ[R] N) (G : M) :
    A G = B G ↔ (A - B) G = (0 : M →ₗ[R] N) G := by
  simp [sub_eq_zero]

/-- The objects on which two actions agree, their equalizer, form the kernel of the difference. -/
theorem agreement_eq_kernel_of_difference (A B : M →ₗ[R] N) :
    LinearMap.eqLocus A B = LinearMap.ker (A - B) :=
  LinearMap.eqLocus_eq_ker_sub A B

/-- The kernel of an action is the set of objects on which it agrees with the zero action. -/
theorem kernel_eq_agreement_with_zero_action (F : M →ₗ[R] N) :
    LinearMap.ker F = LinearMap.eqLocus F 0 := by
  ext G
  simp [LinearMap.mem_eqLocus]

end

end AbstractPhysics.AbstractStructure.CoreForms
