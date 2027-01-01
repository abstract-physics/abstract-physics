import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Tactic
import AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import AbstractPhysics.AbstractStructure.Statistics.Covariance

/-!
# Canonical evolution and madelung form

Node of the theory: `QuantumPhysics.QuantumMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- QU-T001. From `[Q, P] = h`: `P Qⁿ⁺¹ − Qⁿ⁺¹ P = −(n+1) h Qⁿ`. -/
theorem canonical_pow (Q P : A) (h : ℂ) (hc : Q * P - P * Q = h • (1 : A)) (n : ℕ) :
    P * Q ^ (n + 1) - Q ^ (n + 1) * P = (-((n + 1 : ℕ) : ℂ) * h) • Q ^ n := by
  have hPQ : P * Q = Q * P - h • (1 : A) := by rw [← hc]; abel
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, Nat.cast_one]
    rw [hPQ]; simp
  | succ n ih =>
    have e : P * Q ^ (n + 1 + 1) = (P * Q ^ (n + 1)) * Q := by rw [pow_succ, mul_assoc]
    have ih' : P * Q ^ (n + 1) = Q ^ (n + 1) * P + (-((n + 1 : ℕ) : ℂ) * h) • Q ^ n := by
      rw [← ih]; abel
    rw [e, ih', add_mul, mul_assoc, hPQ, mul_sub, mul_smul_comm, mul_one, smul_mul_assoc,
      ← pow_succ, ← mul_assoc, ← pow_succ]
    have : (-((n + 1 + 1 : ℕ) : ℂ) * h) • Q ^ (n + 1)
        = -(h • Q ^ (n + 1)) + (-((n + 1 : ℕ) : ℂ) * h) • Q ^ (n + 1) := by
      rw [← neg_smul, ← add_smul]; congr 1; push_cast; ring
    rw [this]; abel

/-- QU-T001. From `[Q, P] = h`: `Q P² − P² Q = 2h P`. -/
theorem canonical_sq (Q P : A) (h : ℂ) (hc : Q * P - P * Q = h • (1 : A)) :
    Q * (P * P) - (P * P) * Q = (2 * h) • P := by
  have hQP : Q * P = P * Q + h • (1 : A) := by rw [← hc]; abel
  have e : Q * (P * P) = P * (Q * P) + h • P := by
    calc Q * (P * P) = (Q * P) * P := by rw [mul_assoc]
      _ = (P * Q + h • (1 : A)) * P := by rw [hQP]
      _ = P * (Q * P) + h • P := by rw [add_mul, smul_mul_assoc, one_mul, mul_assoc]
  have e2 : P * (Q * P) = P * P * Q + h • P := by
    rw [hQP, mul_add, mul_smul_comm, mul_one, mul_assoc]
  rw [e, e2, two_mul, add_smul]
  abel

/-- QU-T001. The equation of motion of the position for `H = c P² + V`, with `V` commuting
with `Q`: `[Q, H] = 2 c h P`. With `h = iħ` and `c = 1/(2m)`: `[Q, H]/(iħ) = P/m`. -/
theorem heisenberg_position (Q P V : A) (h c : ℂ) (hc : Q * P - P * Q = h • (1 : A))
    (hV : Q * V = V * Q) :
    Q * (c • (P * P) + V) - (c • (P * P) + V) * Q = (2 * c * h) • P := by
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hV]
  have := canonical_sq Q P h hc
  rw [show c • (Q * (P * P)) + V * Q - (c • (P * P * Q) + V * Q)
    = c • (Q * (P * P) - P * P * Q) by rw [smul_sub]; abel, this, smul_smul]
  congr 1; ring

/-- QU-T001. The equation of motion of the momentum for the potential `V = Qⁿ⁺¹`:
`[P, c P² + Qⁿ⁺¹] = −(n+1) h Qⁿ`. With `h = iħ`: `[P, H]/(iħ) = −V'(Q)`. -/
theorem heisenberg_momentum (Q P : A) (h c : ℂ) (hc : Q * P - P * Q = h • (1 : A)) (n : ℕ) :
    P * (c • (P * P) + Q ^ (n + 1)) - (c • (P * P) + Q ^ (n + 1)) * P
      = (-((n + 1 : ℕ) : ℂ) * h) • Q ^ n := by
  rw [← canonical_pow Q P h hc n, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  abel

/-- QU-T001. From `[Q, P] = h`, for every polynomial `V`: `P V(Q) − V(Q) P = −h V'(Q)`. -/
theorem canonical_polynomial (Q P : A) (h : ℂ) (hc : Q * P - P * Q = h • (1 : A))
    (V : Polynomial ℂ) :
    P * Polynomial.aeval Q V - Polynomial.aeval Q V * P
      = (-h) • Polynomial.aeval Q (Polynomial.derivative V) := by
  induction V using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, map_add, smul_add, ← hp, ← hq]; noncomm_ring
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.derivative_monomial, Polynomial.aeval_monomial,
      ← Algebra.smul_def, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, ← smul_sub]
    cases n with
    | zero => simp
    | succ k =>
      rw [canonical_pow Q P h hc k, Nat.add_sub_cancel, smul_smul, smul_smul]
      congr 1; push_cast; ring

/-- QU-T001. The equation of motion of the momentum for a polynomial potential:
`[P, c P² + V(Q)] = −h V'(Q)`. With `h = iħ`: `[P, H]/(iħ) = −V'(Q)`. -/
theorem heisenberg_momentum_polynomial (Q P : A) (h c : ℂ) (hc : Q * P - P * Q = h • (1 : A))
    (V : Polynomial ℂ) :
    P * (c • (P * P) + Polynomial.aeval Q V) - (c • (P * P) + Polynomial.aeval Q V) * P
      = (-h) • Polynomial.aeval Q (Polynomial.derivative V) := by
  rw [← canonical_polynomial Q P h hc V, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  abel

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics

namespace AbstractPhysics.AbstractStructure.Statistics.State

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Statistics AbstractPhysics.QuantumPhysics.QuantumMechanics

section

open ComplexConjugate

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] (s : State A)

/-- QU-T001. The relation of Ehrenfest for the position: `φ([Q, H]) = 2 c h φ(P)`. -/
theorem ehrenfest_position (Q P V : A) (h c : ℂ) (hc : Q * P - P * Q = h • (1 : A))
    (hV : Q * V = V * Q) :
    s.φ (Q * (c • (P * P) + V) - (c • (P * P) + V) * Q) = 2 * c * h * s.φ P := by
  rw [heisenberg_position Q P V h c hc hV, map_smul, smul_eq_mul]

/-- QU-T001. The relation of Ehrenfest for the momentum, for a polynomial potential:
`φ([P, H]) = −h φ(V'(Q))`. -/
theorem ehrenfest_momentum (Q P : A) (h c : ℂ) (hc : Q * P - P * Q = h • (1 : A))
    (V : Polynomial ℂ) :
    s.φ (P * (c • (P * P) + Polynomial.aeval Q V) - (c • (P * P) + Polynomial.aeval Q V) * P)
      = -h * s.φ (Polynomial.aeval Q (Polynomial.derivative V)) := by
  rw [heisenberg_momentum_polynomial Q P h c hc V, map_smul, smul_eq_mul]

/-- QU-T007. For a self-adjoint element, the mean of the square is the square of the mean if
and only if the variance vanishes: in general `φ(F(V)) ≠ F(φ(V))`. -/
theorem mean_of_square_iff (X : A) (hX : star X = X) :
    s.φ (X * X) = s.φ X * s.φ X ↔ s.cov X X = 0 := by
  have hx : conj (s.φ X) = s.φ X := by rw [← s.map_star, hX]
  rw [cov_eq, hX, hx, sub_eq_zero]

/-- QU-T005. The inequality of Cramér and Rao in a state: if `φ(X* ℓ) = −1` (integration by
parts of the score `ℓ` against the centred coordinate `X`), then `1 ≤ φ(X*X) φ(ℓ*ℓ)`. -/
theorem cramer_rao (X ℓ : A) (h : s.φ (star X * ℓ) = -1) :
    1 ≤ (s.φ (star X * X)).re * (s.φ (star ℓ * ℓ)).re := by
  have := s.cauchy_schwarz X ℓ
  rw [h] at this
  simpa using this

end

end AbstractPhysics.AbstractStructure.Statistics.State

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate

variable {R : Type*} [CommRing R]

/-- QU-T002. The stationary amplitude. If `−c u'' + V u = E u` with `u` invertible, then
`B = u'/u` satisfies `B' + B² = c⁻¹ (V − E)`. With `c = ħ²/(2m)`: `2m(V − E)/ħ²`. -/
theorem stationary_riccati (D : R →+ R) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (u ui c ci V E : R) (hu : u * ui = 1) (hcc : c * ci = 1)
    (h : -(c * D (D u)) + V * u = E * u) :
    D (D u * ui) + (D u * ui) * (D u * ui) = ci * (V - E) := by
  rw [log_derivative D hD u ui hu (by rw [mul_comm]; exact hu)]
  linear_combination (-ci * ui) * h + (-(D (D u) * ui)) * hcc + (ci * (V - E)) * hu

/-- QU-T003. The continuity equation. Let `i² = −1`, and let `ψ`, `φ` satisfy the wave
equation and its conjugate, `i ψ_t = −c ψ_xx + V ψ`, `−i φ_t = −c φ_xx + V φ`. Then
`(φψ)_t = i c (φ ψ_x − φ_x ψ)_x`. -/
theorem schrodinger_continuity (Dt Dx : R →+ R)
    (ht : ∀ a b, Dt (a * b) = Dt a * b + a * Dt b)
    (hx : ∀ a b, Dx (a * b) = Dx a * b + a * Dx b)
    (i c V ψ φ : R) (hi : i * i = -1)
    (hψ : i * Dt ψ = -(c * Dx (Dx ψ)) + V * ψ)
    (hφ : -(i * Dt φ) = -(c * Dx (Dx φ)) + V * φ) :
    Dt (φ * ψ) = i * c * Dx (φ * Dx ψ - Dx φ * ψ) := by
  simp only [ht, hx, map_sub]
  linear_combination (-i * φ) * hψ + (i * ψ) * hφ + (φ * Dt ψ + Dt φ * ψ) * hi

/-- QU-T004. The amplitude and phase form of the wave equation. Let `i² = −1` be a constant,
`ψ = R U` with `U_t = i σ_t U`, `U_x = i σ_x U` (so that `U = e^{iσ}`). If
`R_t + 2c R_x σ_x + c R σ_xx = 0` (continuity) and
`R σ_t + c R σ_x² + V R − c R_xx = 0` (modified Hamilton–Jacobi equation, times `R`), then
`i ψ_t = −c ψ_xx + V ψ`. -/
theorem madelung (Dt Dx : R →+ R)
    (ht : ∀ a b, Dt (a * b) = Dt a * b + a * Dt b)
    (hx : ∀ a b, Dx (a * b) = Dx a * b + a * Dx b)
    (i c V Rr U σ : R) (hi : i * i = -1) (hix : Dx i = 0)
    (hUt : Dt U = i * Dt σ * U) (hUx : Dx U = i * Dx σ * U)
    (hcont : Dt Rr + 2 * c * (Dx Rr * Dx σ) + c * Rr * Dx (Dx σ) = 0)
    (hHJ : Rr * Dt σ + c * Rr * (Dx σ * Dx σ) + V * Rr - c * Dx (Dx Rr) = 0) :
    i * Dt (Rr * U) = -(c * Dx (Dx (Rr * U))) + V * (Rr * U) := by
  simp only [ht, hx, hUt, hUx, map_add, hix]
  linear_combination (i * U) * hcont + (-U) * hHJ
    + (Rr * Dt σ * U + c * Rr * Dx σ * Dx σ * U) * hi

/-- QU-T004 (converse). The exact identity behind `madelung`: with `C` the left side of the
continuity equation and `H` that of the modified Hamilton–Jacobi equation,
`i ψ_t + c ψ_xx − V ψ = U (i C − H)`. -/
theorem madelung_identity (Dt Dx : R →+ R)
    (ht : ∀ a b, Dt (a * b) = Dt a * b + a * Dt b)
    (hx : ∀ a b, Dx (a * b) = Dx a * b + a * Dx b)
    (i c V Rr U σ : R) (hi : i * i = -1) (hix : Dx i = 0)
    (hUt : Dt U = i * Dt σ * U) (hUx : Dx U = i * Dx σ * U) :
    i * Dt (Rr * U) + c * Dx (Dx (Rr * U)) - V * (Rr * U)
      = U * (i * (Dt Rr + 2 * c * (Dx Rr * Dx σ) + c * Rr * Dx (Dx σ))
          - (Rr * Dt σ + c * Rr * (Dx σ * Dx σ) + V * Rr - c * Dx (Dx Rr))) := by
  simp only [ht, hx, hUt, hUx, map_add, hix]
  linear_combination (Rr * Dt σ * U + c * Rr * Dx σ * Dx σ * U) * hi

/-- QU-T004 (converse). Where the phase factor does not vanish and the two expressions are
real, the wave equation gives back both equations. -/
theorem madelung_converse_pointwise (u : ℂ) (C H : ℝ) (hu : u ≠ 0)
    (h : u * (Complex.I * C - H) = 0) : C = 0 ∧ H = 0 := by
  have h0 : Complex.I * C - H = 0 := (mul_eq_zero.1 h).resolve_left hu
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp at hre him
  exact ⟨him, hre⟩

/-- QU-T004. The continuity equation in terms of the density `r = R²`:
`(R²)_t + (2c R² σ_x)_x = 2R (R_t + 2c R_x σ_x + c R σ_xx)`. -/
theorem continuity_density (Dt Dx : R →+ R)
    (ht : ∀ a b, Dt (a * b) = Dt a * b + a * Dt b)
    (hx : ∀ a b, Dx (a * b) = Dx a * b + a * Dx b)
    (c Rr σ : R) (hcx : Dx c = 0) (h2 : Dx 2 = 0) :
    Dt (Rr * Rr) + Dx (2 * c * (Rr * Rr) * Dx σ)
      = 2 * Rr * (Dt Rr + 2 * c * (Dx Rr * Dx σ) + c * Rr * Dx (Dx σ)) := by
  simp only [ht, hx, hcx, h2]; ring

/-- QU-T005. The kinetic term in amplitude and phase: for `ψ = R U`, `φ = R U⁻¹` with
`U_x = i σ_x U`, `(U⁻¹)_x = −i σ_x U⁻¹`: `φ_x ψ_x = R_x² + R² σ_x²`. -/
theorem kinetic_decomposition (Dx : R →+ R)
    (hx : ∀ a b, Dx (a * b) = Dx a * b + a * Dx b)
    (i Rr U Ui σ : R) (hi : i * i = -1) (hU : U * Ui = 1)
    (hUx : Dx U = i * Dx σ * U) (hUix : Dx Ui = -(i * Dx σ * Ui)) :
    Dx (Rr * Ui) * Dx (Rr * U) = Dx Rr * Dx Rr + Rr * Rr * (Dx σ * Dx σ) := by
  simp only [hx, hUx, hUix]
  linear_combination (Dx Rr * Dx Rr + Rr * Rr * (Dx σ * Dx σ)) * hU
    + (-(Rr * Rr * Dx σ * Dx σ * U * Ui)) * hi

/-- QU-T005. With `r = R²`: `(r_x)² = 4 r (R_x)²`, so that `(ħ²/4) r_x²/r = ħ² R_x²`. -/
theorem fisher_pointwise (Dx : R →+ R) (hx : ∀ a b, Dx (a * b) = Dx a * b + a * Dx b)
    (Rr : R) : Dx (Rr * Rr) * Dx (Rr * Rr) = 4 * (Rr * Rr) * (Dx Rr * Dx Rr) := by
  simp only [hx]; ring

/-- QU-T006. The symplectic form in amplitude and phase. For variations
`δ_k ψ = (a_k + i R b_k) U`, `δ_k φ = (a_k − i R b_k) U⁻¹` (`a = δR`, `b = δs/ħ`):
`δ₁φ δ₂ψ − δ₂φ δ₁ψ = i (δ₁r b₂ − δ₂r b₁)` with `δ_k r = 2 R a_k`. -/
theorem symplectic_pointwise (i Rr U Ui a₁ a₂ b₁ b₂ : R) (hU : U * Ui = 1) :
    (a₁ - i * Rr * b₁) * Ui * ((a₂ + i * Rr * b₂) * U)
        - (a₂ - i * Rr * b₂) * Ui * ((a₁ + i * Rr * b₁) * U)
      = i * (2 * Rr * a₁ * b₂ - 2 * Rr * a₂ * b₁) := by
  linear_combination (i * (2 * Rr * a₁ * b₂ - 2 * Rr * a₂ * b₁)) * hU

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate

/-- QU-T001. Galilean covariance with the mass as central charge selects the quadratic kinetic
term: `E(p + m v) = E(p) + v p + ½ m v²` for all `p`, `v` if and only if
`E(p) = E(0) + p²/(2m)`. -/
theorem galilean_dispersion (E : ℝ → ℝ) (m : ℝ) (hm : m ≠ 0) :
    (∀ p v, E (p + m * v) = E p + v * p + m * v ^ 2 / 2) ↔ ∀ p, E p = E 0 + p ^ 2 / (2 * m) := by
  constructor
  · intro h p
    have := h 0 (p / m)
    rw [zero_add, mul_div_cancel₀ _ hm] at this
    rw [this]; field_simp; ring
  · intro h p v
    rw [h (p + m * v), h p]; field_simp; ring

/-- QU-T005. The uncertainty relation from the Fisher decomposition: if `Var(Q) I_F ≥ 1` and
`Var(P) = Var_r(s') + ħ² I_F / 4` with `Var_r(s') ≥ 0`, then `Var(Q) Var(P) ≥ ħ²/4`. -/
theorem fisher_uncertainty (vq vs iF hbar : ℝ) (hq : 0 ≤ vq) (hs : 0 ≤ vs)
    (h1 : 1 ≤ vq * iF) : hbar ^ 2 / 4 ≤ vq * (vs + hbar ^ 2 * iF / 4) := by
  nlinarith [mul_nonneg hq hs, sq_nonneg hbar, mul_nonneg (sq_nonneg hbar) (sub_nonneg.mpr h1)]

/-- QU-T004. Single-valuedness: the phase factor `e^{i Δs/ħ}` returns to itself around a loop
if and only if the circulation `Δs` is an integer multiple of `2πħ`. -/
theorem single_valued_iff (Δs hbar : ℝ) (hh : hbar ≠ 0) :
    Complex.exp (Complex.I * ((Δs / hbar : ℝ) : ℂ)) = 1 ↔ ∃ n : ℤ, Δs = 2 * Real.pi * hbar * n := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : ((Δs / hbar : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      apply mul_left_cancel₀ hI
      rw [hn]; push_cast; ring
    have h3 : Δs / hbar = n * (2 * Real.pi) := by exact_mod_cast h2
    rw [div_eq_iff hh] at h3
    rw [h3]; ring
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn]
    have : (2 * Real.pi * hbar * n / hbar : ℝ) = n * (2 * Real.pi) := by field_simp
    rw [this]; push_cast; ring

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate

variable {R : Type*} [CommRing R] {ι : Type*}

/-- QU-T004. The quantum potential as an instance of the second principle, in any number of
directions: for commuting-ring derivations `Dᵢ` and an invertible amplitude `R`, with
`bᵢ = (Dᵢ R) R⁻¹`: `Σᵢ (Dᵢ bᵢ + bᵢ²) = (Σᵢ Dᵢ Dᵢ R) R⁻¹`, that is `∇·b + b·b = ΔR/R`. -/
theorem quantum_potential_instance (s : Finset ι) (D : ι → R →+ R)
    (hD : ∀ i a b, D i (a * b) = D i a * b + a * D i b) (Rr Ri : R) (h : Rr * Ri = 1) :
    ∑ i ∈ s, (D i (D i Rr * Ri) + (D i Rr * Ri) * (D i Rr * Ri))
      = (∑ i ∈ s, D i (D i Rr)) * Ri := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h' : Ri * Rr = 1 := by rw [mul_comm]; exact h
  have hi := deriv_inverse (D i) (hD i) Rr Ri h h'
  rw [hD i, hi]
  ring

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Statistics

section

open ComplexConjugate

variable {A : Type*} [Ring A]

/-- QU-T022. The variation of the integrand of the action of the wave equation with respect
to the conjugate amplitude: for `I = (i/2)(φ Dψ − (Dφ) ψ) − φ h ψ` (with `φ` in the place of
the conjugate of `ψ`, and `i` central with `2 j = i`), replacing `φ` by `φ + e` changes `I` by
`e (i Dψ − h ψ) − D(j e ψ)`: the wave residual paired with the variation, plus an exact
derivative. -/
theorem wave_action_variation (D : A →+ A) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (i j h φ ψ e : A) (hj : j + j = i) (hjc : ∀ a, j * a = a * j) (hDj : D j = 0) :
    (j * ((φ + e) * D ψ - D (φ + e) * ψ) - (φ + e) * h * ψ)
        - (j * (φ * D ψ - D φ * ψ) - φ * h * ψ)
      = e * (i * D ψ - h * ψ) - D (j * (e * ψ)) := by
  rw [map_add, hD, hD, hDj, zero_mul, zero_add, ← hj]
  have h1 : e * ((j + j) * D ψ) = j * (e * D ψ) + j * (e * D ψ) := by
    rw [add_mul, mul_add, ← mul_assoc, ← mul_assoc, ← hjc e]
  rw [mul_sub e, h1]
  noncomm_ring

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics
