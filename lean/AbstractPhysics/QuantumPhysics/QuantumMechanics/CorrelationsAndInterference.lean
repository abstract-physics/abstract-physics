import AbstractPhysics.AbstractStructure.Statistics.Covariance
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Tactic

/-!
# Correlations and interference

Node of the theory: `QuantumPhysics.QuantumMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

open AbstractPhysics.AbstractStructure.Statistics

section

variable {A : Type*} [Ring A]

/-- QU-T008. The square of the correlation element. -/
theorem chsh_square (A₁ A₂ B₁ B₂ : A) (hA₁ : A₁ * A₁ = 1) (hA₂ : A₂ * A₂ = 1)
    (hB₁ : B₁ * B₁ = 1) (hB₂ : B₂ * B₂ = 1)
    (h11 : B₁ * A₁ = A₁ * B₁) (h12 : B₂ * A₁ = A₁ * B₂)
    (h21 : B₁ * A₂ = A₂ * B₁) (h22 : B₂ * A₂ = A₂ * B₂) :
    (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)) * (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂))
      = 4 - (A₁ * A₂ - A₂ * A₁) * (B₁ * B₂ - B₂ * B₁) := by
  set S := B₁ + B₂ with hS
  set D := B₁ - B₂ with hDd
  have hS1 : S * A₁ = A₁ * S := by rw [hS, add_mul, mul_add, h11, h12]
  have hS2 : S * A₂ = A₂ * S := by rw [hS, add_mul, mul_add, h21, h22]
  have hD1 : D * A₁ = A₁ * D := by rw [hDd, sub_mul, mul_sub, h11, h12]
  have hD2 : D * A₂ = A₂ * D := by rw [hDd, sub_mul, mul_sub, h21, h22]
  have hSS : S * S + D * D = 4 := by
    have : S * S + D * D = (B₁ * B₁ + B₁ * B₁) + (B₂ * B₂ + B₂ * B₂) := by
      rw [hS, hDd]; noncomm_ring
    rw [this, hB₁, hB₂]; norm_num
  have hSD : S * D = -(B₁ * B₂ - B₂ * B₁) := by
    have : S * D = B₁ * B₁ - B₂ * B₂ - (B₁ * B₂ - B₂ * B₁) := by rw [hS, hDd]; noncomm_ring
    rw [this, hB₁, hB₂]; simp
  have hDS : D * S = B₁ * B₂ - B₂ * B₁ := by
    have : D * S = B₁ * B₁ - B₂ * B₂ + (B₁ * B₂ - B₂ * B₁) := by rw [hS, hDd]; noncomm_ring
    rw [this, hB₁, hB₂]; simp
  have t1 : A₁ * S * (A₁ * S) = S * S := by
    calc A₁ * S * (A₁ * S) = A₁ * (S * A₁) * S := by noncomm_ring
      _ = A₁ * A₁ * (S * S) := by rw [hS1]; noncomm_ring
      _ = S * S := by rw [hA₁, one_mul]
  have t2 : A₁ * S * (A₂ * D) = A₁ * A₂ * (S * D) := by
    calc A₁ * S * (A₂ * D) = A₁ * (S * A₂) * D := by noncomm_ring
      _ = A₁ * A₂ * (S * D) := by rw [hS2]; noncomm_ring
  have t3 : A₂ * D * (A₁ * S) = A₂ * A₁ * (D * S) := by
    calc A₂ * D * (A₁ * S) = A₂ * (D * A₁) * S := by noncomm_ring
      _ = A₂ * A₁ * (D * S) := by rw [hD1]; noncomm_ring
  have t4 : A₂ * D * (A₂ * D) = D * D := by
    calc A₂ * D * (A₂ * D) = A₂ * (D * A₂) * D := by noncomm_ring
      _ = A₂ * A₂ * (D * D) := by rw [hD2]; noncomm_ring
      _ = D * D := by rw [hA₂, one_mul]
  have expand : (A₁ * S + A₂ * D) * (A₁ * S + A₂ * D)
      = A₁ * S * (A₁ * S) + A₁ * S * (A₂ * D) + A₂ * D * (A₁ * S) + A₂ * D * (A₂ * D) := by
    noncomm_ring
  rw [expand, t1, t2, t3, t4, hSD, hDS, ← hSS]
  noncomm_ring

/-- QU-T008. If `A₁` and `A₂` commute, `C² = 4`. -/
theorem chsh_commuting (A₁ A₂ B₁ B₂ : A) (hA₁ : A₁ * A₁ = 1) (hA₂ : A₂ * A₂ = 1)
    (hB₁ : B₁ * B₁ = 1) (hB₂ : B₂ * B₂ = 1)
    (h11 : B₁ * A₁ = A₁ * B₁) (h12 : B₂ * A₁ = A₁ * B₂)
    (h21 : B₁ * A₂ = A₂ * B₁) (h22 : B₂ * A₂ = A₂ * B₂) (hA : A₁ * A₂ = A₂ * A₁) :
    (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)) * (A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)) = 4 := by
  rw [chsh_square A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ h11 h12 h21 h22, hA, sub_self, zero_mul, sub_zero]

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics

namespace AbstractPhysics.AbstractStructure.Statistics.State

open AbstractPhysics.AbstractStructure.Statistics AbstractPhysics.QuantumPhysics.QuantumMechanics

section

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (s : State A)

/-- QU-T008. For a self-adjoint element, `|φ(C)|² ≤ φ(C²)`. -/
theorem sq_mean_le (C : A) (hC : star C = C) :
    Complex.normSq (s.φ C) ≤ (s.φ (C * C)).re := by
  have h := s.quadratic_decomposition C
  have h2 := s.cov_self_nonneg C
  rw [hC] at h
  linarith

/-- QU-T008. The classical bound: if the square of a self-adjoint correlation element is `4`,
then `|φ(C)|² ≤ 4` in every state. -/
theorem chsh_classical (C : A) (hC : star C = C) (h4 : C * C = 4) :
    Complex.normSq (s.φ C) ≤ 4 := by
  have h := s.sq_mean_le C hC
  rw [h4] at h
  have e : s.φ (4 : A) = 4 := by
    have : (4 : A) = (4 : ℂ) • (1 : A) := by
      rw [Algebra.smul_def, mul_one, map_ofNat]
    rw [this, map_smul, s.map_one]; simp
  rw [e] at h
  simpa using h

end

end AbstractPhysics.AbstractStructure.Statistics.State

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

open AbstractPhysics.AbstractStructure.Statistics

section

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A product of two products with the inner factors exchanged. -/
theorem mul_mul_swap (s p s' p' : A) (h : p * s' = s' * p) :
    (s * p) * (s' * p') = (s * s') * (p * p') := by
  rw [mul_assoc, ← mul_assoc p, h, mul_assoc, ← mul_assoc]

/-- QU-T009. The Pauli product identity. Let `σ₁, σ₂, σ₃` satisfy
`σᵢ σⱼ = δᵢⱼ + i εᵢⱼₖ σₖ`, and let `π₁, π₂, π₃` commute with them. Then
`(σ·π)² = π·π + i (σ₃ [π₁, π₂] + σ₁ [π₂, π₃] + σ₂ [π₃, π₁])`. -/
theorem pauli_product (s₁ s₂ s₃ p₁ p₂ p₃ : A)
    (h11 : s₁ * s₁ = 1) (h22 : s₂ * s₂ = 1) (h33 : s₃ * s₃ = 1)
    (h12 : s₁ * s₂ = Complex.I • s₃) (h21 : s₂ * s₁ = (-Complex.I) • s₃)
    (h23 : s₂ * s₃ = Complex.I • s₁) (h32 : s₃ * s₂ = (-Complex.I) • s₁)
    (h31 : s₃ * s₁ = Complex.I • s₂) (h13 : s₁ * s₃ = (-Complex.I) • s₂)
    (hc : ∀ p ∈ ({p₁, p₂, p₃} : Set A), ∀ s ∈ ({s₁, s₂, s₃} : Set A), p * s = s * p) :
    (s₁ * p₁ + s₂ * p₂ + s₃ * p₃) * (s₁ * p₁ + s₂ * p₂ + s₃ * p₃)
      = p₁ * p₁ + p₂ * p₂ + p₃ * p₃
        + Complex.I • (s₃ * (p₁ * p₂ - p₂ * p₁) + s₁ * (p₂ * p₃ - p₃ * p₂)
          + s₂ * (p₃ * p₁ - p₁ * p₃)) := by
  have c : ∀ p s, p ∈ ({p₁, p₂, p₃} : Set A) → s ∈ ({s₁, s₂, s₃} : Set A) → p * s = s * p :=
    fun p s hp hs => hc p hp s hs
  have m1 : p₁ ∈ ({p₁, p₂, p₃} : Set A) := by simp
  have m2 : p₂ ∈ ({p₁, p₂, p₃} : Set A) := by simp
  have m3 : p₃ ∈ ({p₁, p₂, p₃} : Set A) := by simp
  have n1 : s₁ ∈ ({s₁, s₂, s₃} : Set A) := by simp
  have n2 : s₂ ∈ ({s₁, s₂, s₃} : Set A) := by simp
  have n3 : s₃ ∈ ({s₁, s₂, s₃} : Set A) := by simp
  have expand : (s₁ * p₁ + s₂ * p₂ + s₃ * p₃) * (s₁ * p₁ + s₂ * p₂ + s₃ * p₃)
      = (s₁ * p₁) * (s₁ * p₁) + (s₁ * p₁) * (s₂ * p₂) + (s₁ * p₁) * (s₃ * p₃)
        + (s₂ * p₂) * (s₁ * p₁) + (s₂ * p₂) * (s₂ * p₂) + (s₂ * p₂) * (s₃ * p₃)
        + (s₃ * p₃) * (s₁ * p₁) + (s₃ * p₃) * (s₂ * p₂) + (s₃ * p₃) * (s₃ * p₃) := by
    noncomm_ring
  rw [expand,
    mul_mul_swap s₁ p₁ s₁ p₁ (c _ _ m1 n1), mul_mul_swap s₁ p₁ s₂ p₂ (c _ _ m1 n2),
    mul_mul_swap s₁ p₁ s₃ p₃ (c _ _ m1 n3), mul_mul_swap s₂ p₂ s₁ p₁ (c _ _ m2 n1),
    mul_mul_swap s₂ p₂ s₂ p₂ (c _ _ m2 n2), mul_mul_swap s₂ p₂ s₃ p₃ (c _ _ m2 n3),
    mul_mul_swap s₃ p₃ s₁ p₁ (c _ _ m3 n1), mul_mul_swap s₃ p₃ s₂ p₂ (c _ _ m3 n2),
    mul_mul_swap s₃ p₃ s₃ p₃ (c _ _ m3 n3),
    h11, h22, h33, h12, h21, h23, h32, h31, h13]
  simp only [one_mul, smul_mul_assoc, neg_smul, mul_sub, smul_add, smul_sub, neg_mul]
  abel

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

open AbstractPhysics.AbstractStructure.Statistics

section

/-- QU-T011. Superposition and mixture. The density of a superposition `a ψ₁ + b ψ₂` is the
mixture `|a ψ₁|² + |b ψ₂|²` plus the interference term `2 Re(conj(a ψ₁) · b ψ₂)`. -/
theorem interference (z₁ z₂ : ℂ) :
    Complex.normSq (z₁ + z₂)
      = Complex.normSq z₁ + Complex.normSq z₂ + 2 * ((starRingEnd ℂ) z₁ * z₂).re := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  ring

/-- QU-T011. The interference term vanishes exactly when `conj(z₁) z₂` is purely imaginary;
in particular when one of the two amplitudes vanishes at the point. -/
theorem interference_zero_iff (z₁ z₂ : ℂ) :
    Complex.normSq (z₁ + z₂) = Complex.normSq z₁ + Complex.normSq z₂
      ↔ ((starRingEnd ℂ) z₁ * z₂).re = 0 := by
  rw [interference]
  constructor
  · intro h; linarith
  · intro h; rw [h]; ring

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics
