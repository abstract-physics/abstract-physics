import Mathlib

/-!
# Conditional field equation

Node of the theory: `SpacetimePhysics.GravitationalPhenomena`.
-/

namespace AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

section

open Finset Matrix

/-- hypotheses of `conservation_from_field_equation` force `lam = 0` or `grad = 0` -/
theorem collapse {F Ten Om : Type*} [Field F] [AddCommGroup Ten] [Module F Ten] [AddCommGroup Om] [Module F Om]
    (div : Ten →ₗ[F] Om) (grad : F →+ Om) (g : Ten) (lam : F)
    (hg : ∀ h : F, div (h • g) = grad h) (hlam : grad lam = 0) : lam = 0 ∨ ∀ h, grad h = 0 := by
  have h1 : lam • div g = 0 := by rw [← map_smul, hg, hlam]
  rcases smul_eq_zero.mp h1 with h | h
  · exact Or.inl h
  · right; intro x; rw [← hg, map_smul, h, smul_zero]

/-- and if the metric itself is divergence free (`grad 1 = 0`), every gradient is nought -/
theorem collapse' {F Ten Om : Type*} [Field F] [AddCommGroup Ten] [Module F Ten] [AddCommGroup Om] [Module F Om]
    (div : Ten →ₗ[F] Om) (grad : F →+ Om) (g : Ten)
    (hg : ∀ h : F, div (h • g) = grad h) (h1 : grad 1 = 0) (h : F) : grad h = 0 := by
  have h2 : div g = 0 := by rw [← one_smul F g, hg, h1]
  rw [← hg, map_smul, h2, smul_zero]

/-- Corrected: functions a commutative ring `A` over a field of constants `K`; `div`, `grad` only `K`-linear. -/
theorem conservation_corrected {K A Ten Om : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [AddCommGroup Ten] [Module K Ten] [Module A Ten] [AddCommGroup Om] [Module K Om]
    (div : Ten →ₗ[K] Om) (grad : A →ₗ[K] Om) (g Ric T : Ten) (Scal lam : A) (κ : K)
    (hg : ∀ h : A, div (h • g) = grad h) (hB : (2 : K) • div Ric = grad Scal)
    (hlam : grad lam = 0) (hκ : κ ≠ 0)
    (heq : Ric - ((1 / 2 : K) • Scal) • g + lam • g = κ • T) : div T = 0 := by
  have h := congrArg div heq
  rw [map_add, map_sub, hg, hg, hlam, add_zero, map_smul, map_smul, ← hB, smul_smul] at h
  have h2 : κ • div T = 0 := by rw [← h]; norm_num
  exact (smul_eq_zero.mp h2).resolve_left hκ

/-- With the null source law: conservation holds exactly when `2f - Scal` has gradient nought. -/
theorem conservation_iff_constant {K A Ten Om : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [AddCommGroup Ten] [Module K Ten] [Module A Ten] [AddCommGroup Om] [Module K Om]
    (div : Ten →ₗ[K] Om) (grad : A →ₗ[K] Om) (g Ric T : Ten) (Scal f : A) (κ : K)
    (hg : ∀ h : A, div (h • g) = grad h) (hB : (2 : K) • div Ric = grad Scal)
    (hκ : κ ≠ 0) (hnull : Ric - κ • T = f • g) :
    div T = 0 ↔ grad ((2 : K) • f - Scal) = 0 := by
  have h := congrArg div hnull
  rw [map_sub, map_smul, hg] at h
  have e : grad ((2 : K) • f - Scal) = -((2 * κ) • div T) := by
    rw [map_sub, map_smul, ← hB, ← h, smul_sub, smul_smul]; abel
  rw [e, neg_eq_zero, smul_eq_zero]
  constructor
  · exact Or.inr
  · rintro (h0 | h0)
    · exact absurd h0 (mul_ne_zero two_ne_zero hκ)
    · exact h0

/-- A function that is locally constant on a connected set of any topological
space is constant there: the step from charts to a connected manifold. -/
theorem constant_on_preconnected {M : Type*} [TopologicalSpace M] {Y : Type*} (U : Set M) (f : M → Y)
    (hc : IsPreconnected U) (hloc : ∀ x ∈ U, ∀ᶠ y in nhdsWithin x U, f y = f x) (x y : M) (hx : x ∈ U) (hy : y ∈ U) :
    f x = f y := by
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc
  have hl : IsLocallyConstant (U.domRestrict f) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro ⟨a, ha⟩
    have := hloc a ha
    rw [nhdsWithin_eq_map_subtypeVal ha, Filter.eventually_map] at this
    exact this
  exact hl.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

end

end AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

namespace AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

section

open Finset

variable {n : ℕ}

/-- The derivative of the curvature at a point of normal coordinates, from the third derivatives
`T a d b c e = ∂_b ∂_c ∂_e g_{ad}`. -/
noncomputable def curvDeriv (T : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ) (e a b c d : Fin n) : ℝ :=
  (T a d b c e + T b c a d e - T a c b d e - T b d a c e) / 2

theorem second_bianchi_normal (T : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (h23 : ∀ a d b c e, T a d b c e = T a d c b e) (h34 : ∀ a d b c e, T a d b c e = T a d b e c)
    (e a b c d : Fin n) :
    curvDeriv T e a b c d + curvDeriv T c a b d e + curvDeriv T d a b e c = 0 := by
  simp only [curvDeriv]
  have k1 : T a d b c e = T a d b e c := h34 _ _ _ _ _
  have k2 : T b c a d e = T b c a e d := h34 _ _ _ _ _
  have k3 : T a c b d e = T a c b e d := h34 _ _ _ _ _
  have k4 : T b d a c e = T b d a e c := h34 _ _ _ _ _
  have k5 : T a e b d c = T a e b c d := h34 _ _ _ _ _
  have k6 : T b e a d c = T b e a c d := h34 _ _ _ _ _
  linarith

/-- The curvature derivative of normal coordinates has the two antisymmetries when the metric is symmetric. -/
theorem curvDeriv_antisymm (T : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (h12 : ∀ a d b c e, T a d b c e = T d a b c e) (h23 : ∀ a d b c e, T a d b c e = T a d c b e)
    (e a b c d : Fin n) :
    curvDeriv T e a b c d = -curvDeriv T e b a c d ∧ curvDeriv T e a b c d = -curvDeriv T e a b d c := by
  simp only [curvDeriv]
  have k1 := h12 b c a d e; have k2 := h23 c b a d e
  have k3 := h12 a d b c e; have k4 := h23 d a b c e
  have k5 := h23 a c b d e; have k6 := h23 b d a c e
  constructor <;> linarith [h23 a d b c e, h23 b c a d e, h12 a c b d e, h12 b d a c e, h23 c a b d e, h23 d b a c e,
    h12 c a d b e, h12 d b c a e, h23 a d c b e, h23 b c d a e, h12 a d c b e, h12 b c d a e, h23 c a d b e, h23 d b c a e]

/-- **The contracted identity.** `D e a b c d` the derivative in the direction `e` of the curvature
`R_{abcd}`; `Gi` the inverse metric. Sums over pairs of pairs of indices `((a, c), (b, d))`. -/
theorem contracted_bianchi (Gi : Fin n → Fin n → ℝ) (D : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (h1 : ∀ e a b c d, D e a b c d = -D e b a c d) (h2 : ∀ e a b c d, D e a b c d = -D e a b d c)
    (hB : ∀ e a b c d, D e a b c d + D c a b d e + D d a b e c = 0) (e : Fin n) :
    ∑ p : (Fin n × Fin n) × (Fin n × Fin n), Gi p.1.1 p.1.2 * Gi p.2.1 p.2.2 * D e p.1.1 p.2.1 p.1.2 p.2.2
      = 2 * ∑ p : (Fin n × Fin n) × (Fin n × Fin n), Gi p.1.1 p.1.2 * Gi p.2.1 p.2.2 * D p.1.2 p.1.1 p.2.1 e p.2.2 := by
  have hsum : ∑ p : (Fin n × Fin n) × (Fin n × Fin n), Gi p.1.1 p.1.2 * Gi p.2.1 p.2.2 *
      (D e p.1.1 p.2.1 p.1.2 p.2.2 + D p.1.2 p.1.1 p.2.1 p.2.2 e + D p.2.2 p.1.1 p.2.1 e p.1.2) = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [hB]; ring
  have t2 : ∑ p : (Fin n × Fin n) × (Fin n × Fin n), Gi p.1.1 p.1.2 * Gi p.2.1 p.2.2 * D p.1.2 p.1.1 p.2.1 p.2.2 e
      = -∑ p : (Fin n × Fin n) × (Fin n × Fin n), Gi p.1.1 p.1.2 * Gi p.2.1 p.2.2 * D p.1.2 p.1.1 p.2.1 e p.2.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [h2]; ring
  have t3 : ∑ p : (Fin n × Fin n) × (Fin n × Fin n), Gi p.1.1 p.1.2 * Gi p.2.1 p.2.2 * D p.2.2 p.1.1 p.2.1 e p.1.2
      = -∑ p : (Fin n × Fin n) × (Fin n × Fin n), Gi p.1.1 p.1.2 * Gi p.2.1 p.2.2 * D p.1.2 p.1.1 p.2.1 e p.2.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun p => ?_
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [h1]; ring
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  rw [t2, t3] at hsum
  linarith

/-- The contracted identity for the curvature derivative of normal coordinates: the hypotheses of
`contracted_bianchi` are met by it. -/
theorem contracted_bianchi_normal (Gi : Fin n → Fin n → ℝ) (T : Fin n → Fin n → Fin n → Fin n → Fin n → ℝ)
    (h12 : ∀ a d b c e, T a d b c e = T d a b c e) (h23 : ∀ a d b c e, T a d b c e = T a d c b e)
    (h34 : ∀ a d b c e, T a d b c e = T a d b e c) (e : Fin n) :
    ∑ p : (Fin n × Fin n) × (Fin n × Fin n), Gi p.1.1 p.1.2 * Gi p.2.1 p.2.2 * curvDeriv T e p.1.1 p.2.1 p.1.2 p.2.2
      = 2 * ∑ p : (Fin n × Fin n) × (Fin n × Fin n), Gi p.1.1 p.1.2 * Gi p.2.1 p.2.2 * curvDeriv T p.1.2 p.1.1 p.2.1 e p.2.2 :=
  contracted_bianchi Gi (curvDeriv T) (fun e a b c d => (curvDeriv_antisymm T h12 h23 e a b c d).1)
    (fun e a b c d => (curvDeriv_antisymm T h12 h23 e a b c d).2) (second_bianchi_normal T h23 h34) e

theorem constant_on_connected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set E) (f : E → ℝ)
    (hU : IsOpen U) (hc : IsPreconnected U) (hf : DifferentiableOn ℝ f U)
    (hf' : U.EqOn (fderiv ℝ f) 0) (x y : E) (hx : x ∈ U) (hy : y ∈ U) : f x = f y :=
  hU.is_const_of_fderiv_eq_zero hc hf hf' hx hy

/-- On the line without the origin the sign function has derivative nought and two values. -/
theorem two_components_two_constants :
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun y : ℝ => if 0 < y then (1 : ℝ) else -1) 0 x) ∧
    (fun y : ℝ => if 0 < y then (1 : ℝ) else -1) 1 ≠ (fun y : ℝ => if 0 < y then (1 : ℝ) else -1) (-1) := by
  constructor
  · intro x hx
    rcases lt_or_gt_of_ne hx with h | h
    · refine (hasDerivAt_const x (-1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h] with y hy
      simp [not_lt.mpr (le_of_lt (Set.mem_Iio.mp hy))]
    · refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h] with y hy
      simp [Set.mem_Ioi.mp hy]
  · norm_num

/-- **The motion of a pressureless source.** `m` the divergence of `μ u`, `a` the acceleration of `u`
(`u·∇u`); the divergence of `μ u ⊗ u` is `m u + μ a`. With `g(u,u) = −1` and `g(u,a) = 0` (the
derivative of the normalization): conservation gives `m = 0` and `μ a = 0`. -/
theorem dust_motion {V : Type*} [AddCommGroup V] [Module ℝ V] (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u a : V) (m μ : ℝ)
    (hu : g u u = -1) (ha : g u a = 0) (hc : m • u + μ • a = 0) : m = 0 ∧ μ • a = 0 := by
  have h := congrArg (g u) hc
  simp only [map_add, map_smul, smul_eq_mul, hu, ha, map_zero] at h
  have hm : m = 0 := by linarith
  refine ⟨hm, ?_⟩
  rw [hm, zero_smul, zero_add] at hc
  exact hc

theorem dust_acceleration_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u a : V) (m μ : ℝ)
    (hu : g u u = -1) (ha : g u a = 0) (hc : m • u + μ • a = 0) (hμ : μ ≠ 0) : a = 0 :=
  (smul_eq_zero.mp (dust_motion g u a m μ hu ha hc).2).resolve_left hμ

end

end AbstractPhysics.SpacetimePhysics.GravitationalPhenomena
