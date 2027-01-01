import Mathlib

/-!
# Free and gauge fields

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

theorem first_order_factorization {A : Type*} [Ring A] [Algebra ℂ A] (Γ q : A) (μ : ℂ) (h : Γ * Γ = q) :
    (Complex.I • Γ + μ • (1 : A)) * (Complex.I • Γ - μ • (1 : A)) = -(q + (μ ^ 2) • (1 : A)) := by
  have e : (Complex.I • Γ + μ • (1 : A)) * (Complex.I • Γ - μ • (1 : A))
      = (Complex.I * Complex.I) • (Γ * Γ) - (μ * μ) • (1 : A) := by
    simp only [mul_sub, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    rw [mul_comm μ Complex.I]; abel
  rw [e, h, Complex.I_mul_I]
  simp only [neg_smul, one_smul, pow_two, neg_add]
  abel

theorem curvature_from_commutator {R : Type*} [Ring R] (δ₁ δ₂ : R → R) (A₁ A₂ ψ : R)
    (add₁ : ∀ x y, δ₁ (x + y) = δ₁ x + δ₁ y) (add₂ : ∀ x y, δ₂ (x + y) = δ₂ x + δ₂ y)
    (leib₁ : ∀ x y, δ₁ (x * y) = δ₁ x * y + x * δ₁ y) (leib₂ : ∀ x y, δ₂ (x * y) = δ₂ x * y + x * δ₂ y)
    (comm : δ₁ (δ₂ ψ) = δ₂ (δ₁ ψ)) :
    (δ₁ (δ₂ ψ + A₂ * ψ) + A₁ * (δ₂ ψ + A₂ * ψ)) - (δ₂ (δ₁ ψ + A₁ * ψ) + A₂ * (δ₁ ψ + A₁ * ψ))
      = (δ₁ A₂ - δ₂ A₁ + (A₁ * A₂ - A₂ * A₁)) * ψ := by
  rw [add₁, add₂, leib₁, leib₂, comm]
  noncomm_ring

theorem curvature_conjugation {R : Type*} [Ring R] (U V D₁ D₂ : R) (hVU : V * U = 1) :
    (U * D₁ * V) * (U * D₂ * V) - (U * D₂ * V) * (U * D₁ * V) = U * (D₁ * D₂ - D₂ * D₁) * V := by
  have e1 : (U * D₁ * V) * (U * D₂ * V) = U * D₁ * (V * U) * D₂ * V := by noncomm_ring
  have e2 : (U * D₂ * V) * (U * D₁ * V) = U * D₂ * (V * U) * D₁ * V := by noncomm_ring
  rw [e1, e2, hVU]
  noncomm_ring

theorem telescoping_bound {A : Type*} [NormedRing A] (A₁ A₂ B₁ B₂ : A) :
    ‖A₁ * A₂ - B₁ * B₂‖ ≤ ‖A₁ - B₁‖ * ‖A₂‖ + ‖B₁‖ * ‖A₂ - B₂‖ := by
  have e : A₁ * A₂ - B₁ * B₂ = (A₁ - B₁) * A₂ + B₁ * (A₂ - B₂) := by noncomm_ring
  rw [e]
  calc ‖(A₁ - B₁) * A₂ + B₁ * (A₂ - B₂)‖ ≤ ‖(A₁ - B₁) * A₂‖ + ‖B₁ * (A₂ - B₂)‖ := norm_add_le _ _
    _ ≤ ‖A₁ - B₁‖ * ‖A₂‖ + ‖B₁‖ * ‖A₂ - B₂‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)

theorem connected_moments_agree {ι β : Type*} (C C' : Finset ι → ℂ) (Φ : (Finset ι → ℂ) → β)
    (h : ∀ J, C J = C' J) : Φ C = Φ C' := by
  rw [funext h]

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Filter Topology Polynomial Finset

/-- double counting for any bilinear pairing: `F` antisymmetric, `G` antisymmetric (`G` is `F` with raised indices) -/
theorem density_pairs {W : Type*} [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (F G : Fin 4 → Fin 4 → W) (hF : ∀ i j, F i j = -F j i) (hG : ∀ i j, G i j = -G j i) :
    ∑ i, ∑ j, B (F i j) (G i j) = 2 * ∑ p ∈ univ.filter (fun p : Fin 4 × Fin 4 => p.1 < p.2), B (F p.1 p.2) (G p.1 p.2) := by
  have s : ∀ i j, B (F i j) (G i j) = B (F j i) (G j i) := by
    intro i j; rw [hF i j, hG i j]; simp
  have d : ∀ i, B (F i i) (G i i) = 0 := by
    intro i
    have h : F i i = 0 := by
      have h2 : (2 : ℝ) • F i i = 0 := by rw [two_smul]; nth_rewrite 2 [hF i i]; simp
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [h]; simp
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, d]
  rw [s 1 0, s 2 0, s 2 1, s 3 0, s 3 1, s 3 2]
  simp
  ring

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open MeasureTheory Finset

open scoped ENNReal

/-- 12.1: one integration by parts in one direction of four-dimensional space against a compactly
supported test; the symmetry of the wave operator follows by doing it twice in each direction (by hand). -/
theorem wave_operator_symmetric (u v : EuclideanSpace ℝ (Fin 4) → ℝ) (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (hs : HasCompactSupport v) (e : EuclideanSpace ℝ (Fin 4)) :
    ∫ x, v x * fderiv ℝ (fun y => fderiv ℝ u y e) x e = - ∫ x, fderiv ℝ v x e * fderiv ℝ u x e := by
  have hu1 : ContDiff ℝ 1 (fun y => fderiv ℝ u y e) := (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hv1 : Continuous (fun y => fderiv ℝ v y e) := ((hv.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hd : Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ u y e) x e) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (hv1.mul hu1.continuous).integrable_of_hasCompactSupport ((hs.fderiv_apply ℝ e).mul_right)
  · exact (hv.continuous.mul hd).integrable_of_hasCompactSupport hs.mul_right
  · exact (hv.continuous.mul hu1.continuous).integrable_of_hasCompactSupport hs.mul_right
  · exact fun x _ => hv.differentiable (by norm_num) x
  · exact fun x _ => hu1.differentiable (by norm_num) x

/-- 12.5: radial integral of a linear response in field-strength space -/
theorem radial_density {W : Type*} [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (g : ℝ) (F : W) :
    ∫ τ in (0:ℝ)..1, B ((1 / g^2) • (τ • F)) F = B F F / (2 * g^2) := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, integral_id]; ring

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
