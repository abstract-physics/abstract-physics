import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Algebra.Basic
import Mathlib

/-!
# First order operator

Node of the theory: `QuantumPhysics.QuantumFieldTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Finset

variable {ι : Type*}

variable {A : Type*} [Ring A] [Algebra ℝ A]

theorem clifford_square [Fintype ι] (γ : ι → A) (η : ι → ι → ℝ) (p : ι → ℝ)
    (h : ∀ i j, γ i * γ j + γ j * γ i = (2 * η i j) • (1 : A)) :
    (2 : ℝ) • ((∑ i, p i • γ i) * (∑ j, p j • γ j)) = (2 * ∑ i, ∑ j, η i j * p i * p j) • (1 : A) := by
  have e1 : (∑ i, p i • γ i) * (∑ j, p j • γ j) = ∑ i, ∑ j, (p i * p j) • (γ i * γ j) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [smul_mul_smul_comm]
  have e2 : (∑ i, ∑ j, (p i * p j) • (γ i * γ j)) = ∑ i, ∑ j, (p i * p j) • (γ j * γ i) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [mul_comm (p j) (p i)]
  have e3 : (2 : ℝ) • ((∑ i, p i • γ i) * (∑ j, p j • γ j))
      = ∑ i, ∑ j, (p i * p j) • (γ i * γ j + γ j * γ i) := by
    rw [two_smul]
    nth_rewrite 2 [e1]
    rw [e2, e1, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [smul_add]
  rw [e3, Finset.mul_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl; intro j _
  rw [h i j, smul_smul]
  congr 1; ring

/-- The Clifford square in a frame: if the elements `γ i` satisfy the relations of a form `η`, the
elements `e i • γ i` satisfy those of the form `e i * e j * η i j`, and the square of the symbol is
that form on the covector times the unit. -/
theorem frame_clifford_square [Fintype ι] (γ : ι → A) (η : ι → ι → ℝ) (e p : ι → ℝ)
    (h : ∀ i j, γ i * γ j + γ j * γ i = (2 * η i j) • (1 : A)) :
    (2 : ℝ) • ((∑ i, p i • (e i • γ i)) * (∑ j, p j • (e j • γ j)))
      = (2 * ∑ i, ∑ j, (e i * e j * η i j) * p i * p j) • (1 : A) := by
  apply clifford_square (fun i => e i • γ i) (fun i j => e i * e j * η i j) p
  intro i j
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (e j) (e i), ← smul_add, h, smul_smul]
  congr 1
  ring

/-- If `D ψ = m ψ` for an operator with `D * D = q • 1`, then `q ψ = m² ψ` (written in the
algebra: `D * ψ = m • ψ` gives `q • ψ = (m ^ 2) • ψ`). -/
theorem dirac_implies_second_order (D ψ : A) (q m : ℝ) (hD : D * D = q • (1 : A))
    (hψ : D * ψ = m • ψ) : q • ψ = (m ^ 2) • ψ := by
  have : D * (D * ψ) = q • ψ := by rw [← mul_assoc, hD, smul_mul_assoc, one_mul]
  rw [← this, hψ, mul_smul_comm, hψ, smul_smul]
  congr 1; ring

theorem plane_wave_second_order (ω k c m φ : ℝ) (hφ : φ ≠ 0) :
    (-(ω ^ 2) + c ^ 2 * k ^ 2 + m ^ 2) * φ = 0 ↔ ω ^ 2 = c ^ 2 * k ^ 2 + m ^ 2 := by
  constructor
  · intro h
    have := (mul_eq_zero.mp h).resolve_right hφ
    linarith
  · intro h; rw [h]; ring

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory

namespace AbstractPhysics.QuantumPhysics.QuantumFieldTheory

section

open Filter Topology

/-- the Clifford step with commuting derivatives (elements of the algebra) instead of real numbers -/
theorem clifford_commuting {A ι : Type*} [Ring A] [Algebra ℝ A] [Fintype ι] (γ p : ι → A) (η : ι → ι → ℝ)
    (h : ∀ i j, γ i * γ j + γ j * γ i = (2 * η i j) • (1 : A)) (hp : ∀ i j, p i * p j = p j * p i)
    (hg : ∀ i j, p i * γ j = γ j * p i) :
    (2 : ℝ) • ((∑ i, γ i * p i) * (∑ j, γ j * p j)) = (2 : ℝ) • ∑ i, ∑ j, η i j • (p i * p j) := by
  have e1 : (∑ i, γ i * p i) * (∑ j, γ j * p j) = ∑ i, ∑ j, γ i * γ j * (p i * p j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← mul_assoc (p i), hg i j]; simp only [mul_assoc]
  have e2 : ∑ i, ∑ j, γ i * γ j * (p i * p j) = ∑ i, ∑ j, γ j * γ i * (p i * p j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hp]
  rw [e1, two_smul]
  nth_rewrite 2 [e2]
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_mul, h, smul_mul_assoc, one_mul, smul_smul]

end

end AbstractPhysics.QuantumPhysics.QuantumFieldTheory
