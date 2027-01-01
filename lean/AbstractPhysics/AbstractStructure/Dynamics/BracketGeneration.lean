import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# Bracket generation

Node of the theory: `AbstractStructure.Dynamics`.
-/

namespace AbstractPhysics.AbstractStructure.Dynamics

section

open Finset Nat

/-- M4-D002. A bracket on a ring: additive in the first argument, antisymmetric, with the
Jacobi identity, and a derivation of the product in the first argument. -/
structure Bracket (A : Type*) [Ring A] where
  br : A → A → A
  add_left : ∀ a b c, br (a + b) c = br a c + br b c
  antisymm : ∀ a b, br a b = -br b a
  jacobi : ∀ a b c, br (br a b) c + br (br b c) a + br (br c a) b = 0
  leibniz : ∀ a b c, br (a * b) c = br a c * b + a * br b c

end

end AbstractPhysics.AbstractStructure.Dynamics

namespace AbstractPhysics.AbstractStructure.Dynamics.Bracket

open AbstractPhysics.AbstractStructure.Dynamics

section

open Finset Nat

variable {A : Type*} [Ring A] (𝓑 : Bracket A)

theorem neg_left (a c : A) : 𝓑.br (-a) c = -𝓑.br a c := by
  have h := 𝓑.add_left a (-a) c
  have h0 : 𝓑.br 0 c = 0 := by
    have := 𝓑.add_left 0 0 c
    simpa using this
  rw [add_neg_cancel, h0] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem add_right (a b c : A) : 𝓑.br a (b + c) = 𝓑.br a b + 𝓑.br a c := by
  rw [𝓑.antisymm, 𝓑.add_left, 𝓑.antisymm b a, 𝓑.antisymm c a]; abel

theorem neg_right (a c : A) : 𝓑.br a (-c) = -𝓑.br a c := by
  rw [𝓑.antisymm, 𝓑.neg_left, 𝓑.antisymm c a]; simp

/-- The bracket is a derivation of the product in the second argument also. -/
theorem leibniz_right (a b c : A) : 𝓑.br a (b * c) = 𝓑.br a b * c + b * 𝓑.br a c := by
  rw [𝓑.antisymm, 𝓑.leibniz, 𝓑.antisymm b a, 𝓑.antisymm c a]
  simp only [neg_mul, mul_neg, neg_add, neg_neg]

/-- M4-D002. The generator associated with `H`. -/
def gen (H : A) (a : A) : A := 𝓑.br a H

/-- M4-T015. The generator is a derivation of the product. -/
theorem gen_mul (H a b : A) : 𝓑.gen H (a * b) = 𝓑.gen H a * b + a * 𝓑.gen H b :=
  𝓑.leibniz a b H

theorem gen_add (H a b : A) : 𝓑.gen H (a + b) = 𝓑.gen H a + 𝓑.gen H b := 𝓑.add_left a b H

/-- M4-T015. The generator is a derivation of the bracket. -/
theorem gen_bracket (H a b : A) :
    𝓑.gen H (𝓑.br a b) = 𝓑.br (𝓑.gen H a) b + 𝓑.br a (𝓑.gen H b) := by
  have h := 𝓑.jacobi a b H
  unfold gen
  have e1 : 𝓑.br (𝓑.br b H) a = -𝓑.br a (𝓑.br b H) := 𝓑.antisymm _ _
  have e2 : 𝓑.br (𝓑.br H a) b = -𝓑.br (𝓑.br a H) b := by
    rw [𝓑.antisymm H a, 𝓑.neg_left]
  rw [e1, e2] at h
  have := eq_neg_of_add_eq_zero_left h
  rw [add_assoc] at h
  rw [eq_neg_of_add_eq_zero_left h]; abel

end

end AbstractPhysics.AbstractStructure.Dynamics.Bracket

namespace AbstractPhysics.AbstractStructure.Dynamics

section

open Finset Nat

/-- M4-T015. The commutator, multiplied by any scalar, is a bracket. -/
def commutatorBracket {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (c : k) : Bracket A where
  br a b := c • (a * b - b * a)
  add_left a b d := by rw [← smul_add]; congr 1; noncomm_ring
  antisymm a b := by rw [← smul_neg]; congr 1; noncomm_ring
  jacobi a b d := by
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← smul_add]
    rw [show (a * b - b * a) * d - d * (a * b - b * a) + ((b * d - d * b) * a
      - a * (b * d - d * b)) + ((d * a - a * d) * b - b * (d * a - a * d)) = 0 by noncomm_ring]
    simp
  leibniz a b d := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add]; congr 1; noncomm_ring

@[simp] theorem commutatorBracket_br {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (c : k)
    (a b : A) : (commutatorBracket c : Bracket A).br a b = c • (a * b - b * a) := rfl

/-- M4-T015. Two commuting derivations `D₁`, `D₂` of a commutative ring give the bracket
`{f, g} = D₁f · D₂g − D₂f · D₁g` (the Poisson bracket of one canonical pair). -/
def poissonBracket {A : Type*} [CommRing A] (D₁ D₂ : A →+ A)
    (h₁ : ∀ a b, D₁ (a * b) = D₁ a * b + a * D₁ b)
    (h₂ : ∀ a b, D₂ (a * b) = D₂ a * b + a * D₂ b)
    (hc : ∀ a, D₂ (D₁ a) = D₁ (D₂ a)) : Bracket A where
  br f g := D₁ f * D₂ g - D₂ f * D₁ g
  add_left a b c := by simp only [map_add]; ring
  antisymm a b := by ring
  jacobi a b c := by
    simp only [map_sub, h₁, h₂, hc]; ring
  leibniz a b c := by simp only [h₁, h₂]; ring

@[simp] theorem poissonBracket_br {A : Type*} [CommRing A] (D₁ D₂ : A →+ A)
    (h₁ : ∀ a b, D₁ (a * b) = D₁ a * b + a * D₁ b)
    (h₂ : ∀ a b, D₂ (a * b) = D₂ a * b + a * D₂ b)
    (hc : ∀ a, D₂ (D₁ a) = D₁ (D₂ a)) (f g : A) :
    (poissonBracket D₁ D₂ h₁ h₂ hc).br f g = D₁ f * D₂ g - D₂ f * D₁ g := rfl

end

end AbstractPhysics.AbstractStructure.Dynamics

namespace AbstractPhysics.AbstractStructure.Dynamics

section

open Finset Nat

variable {A : Type*} [CommRing A]

/-- M4-T016. Let `f ⋆ g = f g + ε m₁(f,g) + ε² m₂(f,g) + …` be associative to first order in
`ε` over a commutative product. Then `P(f,g) = m₁(f,g) − m₁(g,f)` is a derivation in its
first argument. -/
theorem deformation_leibniz (m₁ : A → A → A)
    (h1 : ∀ f g h, m₁ (f * g) h + m₁ f g * h = m₁ f (g * h) + f * m₁ g h) (f g h : A) :
    m₁ (f * g) h - m₁ h (f * g)
      = f * (m₁ g h - m₁ h g) + (m₁ f h - m₁ h f) * g := by
  have e1 := h1 f g h
  have e2 := h1 h f g
  have e3 := h1 f h g
  rw [mul_comm h g] at e3
  rw [mul_comm h f] at e2
  linear_combination e1 + e2 - e3

/-- M4-T016. If the deformation is associative to second order, `P(f,g) = m₁(f,g) − m₁(g,f)`
satisfies the Jacobi identity. -/
theorem deformation_jacobi (m₁ : A →+ A →+ A) (m₂ : A → A → A)
    (h2 : ∀ f g h, m₂ (f * g) h + m₁ (m₁ f g) h + m₂ f g * h
      = m₂ f (g * h) + m₁ f (m₁ g h) + f * m₂ g h) (f g h : A) :
    (m₁ (m₁ f g - m₁ g f) h - m₁ h (m₁ f g - m₁ g f))
      + (m₁ (m₁ g h - m₁ h g) f - m₁ f (m₁ g h - m₁ h g))
      + (m₁ (m₁ h f - m₁ f h) g - m₁ g (m₁ h f - m₁ f h)) = 0 := by
  have a1 := h2 f g h
  have a2 := h2 g f h
  have a3 := h2 g h f
  have a4 := h2 h g f
  have a5 := h2 h f g
  have a6 := h2 f h g
  rw [mul_comm g f] at a2
  rw [mul_comm h f] at a3
  rw [mul_comm h g, mul_comm g f] at a4
  rw [mul_comm h f] at a5
  rw [mul_comm h g] at a6
  simp only [map_sub, AddMonoidHom.sub_apply]
  linear_combination a1 - a2 + a3 - a4 + a5 - a6

end

end AbstractPhysics.AbstractStructure.Dynamics

namespace AbstractPhysics.AbstractStructure.Dynamics

section

open Finset Nat

variable {A : Type*} [AddCommGroup A]

/-- M4-T017. General Leibniz rule: if `D` is a derivation of a biadditive operation `μ`,
`Dⁿ μ(a,b) = Σ_{i+j=n} C(n,i) μ(Dⁱa, Dʲb)`. -/
theorem iterate_bilin (μ : A →+ A →+ A) (D : A →+ A)
    (hD : ∀ a b, D (μ a b) = μ (D a) b + μ a (D b)) (n : ℕ) (a b : A) :
    D^[n] (μ a b) = ∑ ij ∈ antidiagonal n, choose n ij.1 • μ (D^[ij.1] a) (D^[ij.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := A) (fun i j => μ (D^[i] a) (D^[j] b)) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, hD, smul_add,
      sum_add_distrib]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun ⟨i, j⟩ hij ↦ ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

end

end AbstractPhysics.AbstractStructure.Dynamics

namespace AbstractPhysics.AbstractStructure.Dynamics

section

open Finset Nat

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- M4-T017. The formal flow of an additive map `D`: the series `Σ zⁿ Dⁿa / n!`. -/
noncomputable def flow (D : A →+ A) (a : A) : PowerSeries A :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • D^[n] a

@[simp] theorem coeff_flow (D : A →+ A) (a : A) (n : ℕ) :
    PowerSeries.coeff n (flow D a) = ((n.factorial : ℚ)⁻¹) • D^[n] a := by
  simp [flow]

/-- The flow begins with the identity. -/
theorem flow_constantCoeff (D : A →+ A) (a : A) : PowerSeries.constantCoeff (flow D a) = a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_flow]; simp

/-- Coefficientwise form of the flow of a biadditive operation: if `D` is a derivation of `μ`,
`(1/n!) Dⁿ μ(a,b) = Σ_{i+j=n} μ(Dⁱa/i!, Dʲb/j!)`. -/
theorem flow_bilin (μ : A →+ A →+ A) (D : A →+ A)
    (hD : ∀ a b, D (μ a b) = μ (D a) b + μ a (D b)) (n : ℕ) (a b : A) :
    ((n.factorial : ℚ)⁻¹) • D^[n] (μ a b)
      = ∑ ij ∈ antidiagonal n, μ (((ij.1.factorial : ℚ)⁻¹) • D^[ij.1] a)
          (((ij.2.factorial : ℚ)⁻¹) • D^[ij.2] b) := by
  rw [iterate_bilin μ D hD, smul_sum]
  refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
  have hn : i + j = n := mem_antidiagonal.1 hij
  subst hn
  simp only [map_rat_smul, AddMonoidHom.smul_apply]
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul]
  congr 1
  have hf : (((i + j).factorial : ℕ) : ℚ) = (i + j).choose i * i.factorial * j.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this.symm
  rw [hf]
  have h1 : ((i + j).choose i : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right i j)).ne'
  have h2 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h3 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  field_simp

/-- M4-T017. The formal flow of a derivation is multiplicative: `T(ab) = T(a) T(b)`. -/
theorem flow_mul (D : A →+ A) (hD : ∀ a b, D (a * b) = D a * b + a * D b) (a b : A) :
    flow D (a * b) = flow D a * flow D b := by
  ext n
  rw [coeff_flow, PowerSeries.coeff_mul]
  have h := flow_bilin (AddMonoidHom.mul (R := A)) D (by simpa using hD) n a b
  simpa using h

/-- M4-T017. The coefficients of the flow are divided powers:
`(Dⁱ/i!) (Dʲ/j!) = C(i+j, i) Dⁱ⁺ʲ/(i+j)!`. This is the group law `T(z) T(w) = T(z+w)`. -/
theorem flow_coeff_comp (D : A →+ A) (i j : ℕ) (a : A) :
    ((i.factorial : ℚ)⁻¹) • D^[i] (((j.factorial : ℚ)⁻¹) • D^[j] a)
      = ((i + j).choose i : ℚ) • (((i + j).factorial : ℚ)⁻¹) • D^[i + j] a := by
  have hD : ∀ (q : ℚ) (x : A), D^[i] (q • x) = q • D^[i] x := by
    intro q x
    induction i with
    | zero => simp
    | succ i ih => simp only [Function.iterate_succ_apply', ih, map_rat_smul]
  rw [hD, smul_smul, smul_smul, ← Function.iterate_add_apply]
  congr 1
  have hf : (((i + j).factorial : ℕ) : ℚ) = (i + j).choose i * i.factorial * j.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this.symm
  rw [hf]
  have h1 : ((i + j).choose i : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right i j)).ne'
  have h2 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h3 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  field_simp

end

end AbstractPhysics.AbstractStructure.Dynamics
