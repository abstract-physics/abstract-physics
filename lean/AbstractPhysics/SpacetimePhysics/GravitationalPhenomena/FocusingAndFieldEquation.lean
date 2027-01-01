import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic
import AbstractPhysics.AbstractStructure.CoreForms.QuadraticGeneration
import AbstractPhysics.AbstractStructure.Dynamics.LinearizedFlow
import AbstractPhysics.AbstractStructure.Dynamics.DeterminantOfLift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Focusing and field equation

Node of the theory: `SpacetimePhysics.GravitationalPhenomena`.
-/

namespace AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Dynamics

section

open Matrix Finset

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

omit [Algebra k A] in
/-- CL-T003. From the equation of deviation `D²J + CJ = 0` with `J` invertible:
`B = (DJ)J⁻¹` satisfies `DB + B² = −C`. -/
theorem riccati_of_jacobi (D : A →+ A) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (J Ji C : A) (h1 : J * Ji = 1) (h2 : Ji * J = 1) (hJ : D (D J) + C * J = 0) :
    D (D J * Ji) + (D J * Ji) * (D J * Ji) = -C := by
  rw [log_derivative D hD J Ji h1 h2, eq_neg_of_add_eq_zero_left hJ, neg_mul, mul_assoc, h1,
    mul_one]

/-- CL-T003. The trace form. Let `φ` be a normalized linear functional that commutes with the
derivation. If `DB + B² = −C`, then with `b = φ(B)` and `σ = B − b`:
`Db + b² + φ(σ²) = −φ(C)`. -/
theorem raychaudhuri_trace (D : A →+ A) (d : k →+ k) (φ : A →ₗ[k] k) (hφ1 : φ 1 = 1)
    (hφD : ∀ a, φ (D a) = d (φ a)) (B C : A) (h : D B + B * B = -C) :
    d (φ B) + φ B * φ B + φ ((B - φ B • (1 : A)) * (B - φ B • (1 : A))) = -φ C := by
  have e : φ ((B - φ B • (1 : A)) * (B - φ B • (1 : A))) = φ (B * B) - φ B * φ B := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub,
      map_smul, smul_eq_mul, hφ1]
    ring
  rw [e, ← hφD, ← map_neg, ← h, map_add]; ring

end

end AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

namespace AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Dynamics

section

open Matrix Finset

/-- CL-T003. For a symmetric real matrix, `tr(σ²) ≥ 0`: the shear term is a variance. -/
theorem shear_nonneg {n : Type*} [Fintype n] (σ : Matrix n n ℝ) (h : σᵀ = σ) :
    0 ≤ trace (σ * σ) := by
  have e : trace (σ * σ) = ∑ i, ∑ j, σ i j * σ i j := by
    rw [trace]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    have := congrFun (congrFun h i) j
    rw [transpose_apply] at this
    rw [this]
  rw [e]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => mul_self_nonneg _

/-- CL-T004. Focusing. If `θ' ≤ −θ²/d` on `[0, L]` and `θ(0) < 0`, then `L < d/|θ(0)|`:
the solution cannot be continued to the parameter `d/|θ(0)|`. -/
theorem focusing (θ θ' : ℝ → ℝ) (d L : ℝ) (hd : 0 < d) (hL : 0 ≤ L)
    (hderiv : ∀ t, HasDerivAt θ (θ' t) t)
    (hineq : ∀ t ∈ Set.Icc 0 L, θ' t ≤ -(θ t) ^ 2 / d) (h0 : θ 0 < 0) :
    L < d / (-θ 0) := by
  have hcont : Continuous θ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  -- θ is antitone on [0, L]
  have hanti : AntitoneOn θ (Set.Icc 0 L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L) hcont.continuousOn
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    have := hineq t ⟨ht.1.le, ht.2.le⟩
    have h2 : 0 ≤ (θ t) ^ 2 / d := div_nonneg (sq_nonneg _) hd.le
    have h3 : -(θ t) ^ 2 / d = -((θ t) ^ 2 / d) := by ring
    linarith
  have hneg : ∀ t ∈ Set.Icc 0 L, θ t < 0 := fun t ht =>
    lt_of_le_of_lt (hanti ⟨le_rfl, hL⟩ ht ht.1) h0
  -- the function u(t) = −1/θ(t) + t/d is antitone on [0, L]
  let u : ℝ → ℝ := fun t => -(θ t)⁻¹ + t / d
  have hu : ∀ t ∈ Set.Icc 0 L, HasDerivAt u (θ' t / (θ t) ^ 2 + 1 / d) t := by
    intro t ht
    have hne : θ t ≠ 0 := (hneg t ht).ne
    have h1 := ((hderiv t).inv hne).neg
    have h2 := (hasDerivAt_id t).div_const d
    have := h1.add h2
    have e : u = (-θ⁻¹ + fun x => id x / d) := by
      funext x; simp [u]
    rw [e]
    convert this using 1
    ring
  have huanti : AntitoneOn u (Set.Icc 0 L) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 L)
      (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_) ?_
    · rw [interior_Icc] at ht
      exact (hu t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htI : t ∈ Set.Icc 0 L := ⟨ht.1.le, ht.2.le⟩
      rw [(hu t htI).deriv]
      have hne : θ t ≠ 0 := (hneg t htI).ne
      have hpos : 0 < (θ t) ^ 2 := by positivity
      have := hineq t htI
      have h3 : θ' t / (θ t) ^ 2 ≤ -(1 / d) := by
        rw [div_le_iff₀ hpos]
        have : -(θ t) ^ 2 / d = -(1 / d) * (θ t) ^ 2 := by ring
        linarith
      linarith
  have hfin := huanti ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩ hL
  simp only [u, zero_div, add_zero] at hfin
  have hLneg := hneg L ⟨hL, le_rfl⟩
  have h1 : 0 < -(θ L)⁻¹ := by
    rw [neg_pos]; exact inv_lt_zero.mpr hLneg
  have h2 : L / d < -(θ 0)⁻¹ := by linarith
  have h3 : -(θ 0)⁻¹ = 1 / (-θ 0) := by
    rw [one_div, inv_neg]
  rw [h3, div_lt_div_iff₀ hd (by linarith)] at h2
  rw [lt_div_iff₀ (by linarith)]
  linarith

end

end AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

namespace AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Dynamics

section

open Matrix Finset

variable {m : ℕ}

/-- The Minkowski form of signature `(−, +, …, +)` on `ℝ^{1+m}`. -/
def minkowski (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  diagonal fun i => if i = 0 then -1 else 1

/-- The quadratic form of a matrix on a combination of three basis vectors. -/
theorem quad_three (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (a b c : Fin (m + 1))
    (x y z : ℝ) :
    (x • Pi.single a (1 : ℝ) + y • Pi.single b 1 + z • Pi.single c 1) ⬝ᵥ
        S *ᵥ (x • Pi.single a (1 : ℝ) + y • Pi.single b 1 + z • Pi.single c 1)
      = x * x * S a a + x * y * S a b + x * z * S a c + y * x * S b a + y * y * S b b
        + y * z * S b c + z * x * S c a + z * y * S c b + z * z * S c c := by
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, single_one_dotProduct, mulVec_single_one, smul_eq_mul, Pi.add_apply,
    Pi.smul_apply, col_apply]
  ring

/-- CL-T005. Null-cone lemma: a symmetric matrix whose quadratic form vanishes on every null
vector of the Minkowski form is a multiple of the Minkowski form. -/
theorem null_cone (S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hS : ∀ a b, S a b = S b a)
    (h : ∀ k : Fin (m + 1) → ℝ, k ⬝ᵥ minkowski m *ᵥ k = 0 → k ⬝ᵥ S *ᵥ k = 0) :
    S = (-S 0 0) • minkowski m := by
  have hη : ∀ a b, minkowski m a b = if a = b then (if a = 0 then -1 else 1) else 0 := by
    intro a b; rw [minkowski, diagonal_apply]
  -- step 1: i ≠ 0
  have f1 : ∀ i : Fin (m + 1), i ≠ 0 → S 0 i = 0 ∧ S i i = -S 0 0 := by
    intro i hi
    have hi' : (0 : Fin (m + 1)) ≠ i := fun h => hi h.symm
    have p := h ((1 : ℝ) • Pi.single 0 (1 : ℝ) + (1 : ℝ) • Pi.single i 1 + (0 : ℝ) • Pi.single i 1) (by
      rw [quad_three]; simp [hη, hi, hi'])
    have q := h ((1 : ℝ) • Pi.single 0 (1 : ℝ) + (-1 : ℝ) • Pi.single i 1 + (0 : ℝ) • Pi.single i 1) (by
      rw [quad_three]; simp [hη, hi, hi'])
    rw [quad_three] at p q
    have hs := hS i 0
    constructor <;> nlinarith [p, q, hs]
  -- step 2: i, j ≠ 0, i ≠ j
  have f2 : ∀ i j : Fin (m + 1), i ≠ 0 → j ≠ 0 → i ≠ j → S i j = 0 := by
    intro i j hi hj hij
    have hi' : (0 : Fin (m + 1)) ≠ i := fun h => hi h.symm
    have hj' : (0 : Fin (m + 1)) ≠ j := fun h => hj h.symm
    have hji : j ≠ i := fun h => hij h.symm
    have p := h ((5 : ℝ) • Pi.single 0 (1 : ℝ) + (3 : ℝ) • Pi.single i 1 + (4 : ℝ) • Pi.single j 1) (by
      rw [quad_three]; simp [hη, hi, hj, hi', hj', hij, hji]; norm_num)
    rw [quad_three] at p
    obtain ⟨a1, a2⟩ := f1 i hi
    obtain ⟨b1, b2⟩ := f1 j hj
    have s1 := hS i 0
    have s2 := hS j 0
    have s3 := hS j i
    nlinarith [p, a1, a2, b1, b2, s1, s2, s3]
  ext a b
  rw [Matrix.smul_apply, hη, smul_eq_mul]
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb; simp
    · have hb' : (0 : Fin (m + 1)) ≠ b := fun h => hb h.symm
      simp [hb', (f1 b hb).1]
  · by_cases hb : b = 0
    · subst hb
      rw [hS a 0, (f1 a ha).1]; simp [ha]
    · by_cases hab : a = b
      · subst hab; simp [ha, (f1 a ha).2]
      · simp [hab, f2 a b ha hb hab]

end

end AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

namespace AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Dynamics

section

open Matrix Finset

variable {F Ten Om : Type*} [CommRing F] [AddCommGroup Ten] [Module F Ten] [AddCommGroup Om]

/-- CL-T006. The step through the contracted Bianchi identity. Let `div` be an additive map
on tensors with `div (h g) = grad h` (compatibility of the metric), `div T = 0`
(conservation) and `2 div Ric = grad Scal` (contracted Bianchi identity). If
`Ric − T = f g`, then `grad (2f − Scal) = 0`. -/
theorem bianchi_step (div : Ten →+ Om) (grad : F →+ Om) (g Ric T : Ten) (Scal f : F)
    (hg : ∀ h : F, div (h • g) = grad h) (hT : div T = 0)
    (hB : div Ric + div Ric = grad Scal) (hnull : Ric - T = f • g) :
    grad (f + f - Scal) = 0 := by
  have h1 : div Ric = grad f := by
    have := congrArg div hnull
    rwa [map_sub, hT, sub_zero, hg] at this
  rw [map_sub, map_add, ← h1, hB, sub_self]

omit [AddCommGroup Om] in
/-- CL-T006. The field equation: if `Ric − T = f g` and `f = h − Λ` with `2h = Scal`, then
`Ric − h g + Λ g = T`, that is `Ric − ½ Scal g + Λ g = T`. -/
theorem field_equation (g Ric T : Ten) (f h Λ : F) (hnull : Ric - T = f • g)
    (hf : f = h - Λ) : Ric - h • g + Λ • g = T := by
  have : Ric = T + f • g := by rw [← hnull]; abel
  rw [this, hf, sub_smul]; abel

end

end AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

namespace AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Dynamics

section

open Matrix Finset

/-- CL-T007. The Newtonian counterpart: for `H = p²/(2m) + mΦ`, with `Q' = μP`, `P' = −(m C) Q`
(`C = Hess Φ`) and `μ m = 1`: `B = μ P Q⁻¹` satisfies `B' + B² = −C`. -/
theorem newton_focusing {A : Type*} [Ring A] (D : A →+ A)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (Q Qi P C μ m : A) (h1 : Q * Qi = 1)
    (h2 : Qi * Q = 1) (hμ : D μ = 0) (hμm : μ * m = 1) (hQ : D Q = μ * P)
    (hP : D P = -(m * C) * Q) :
    D (μ * (P * Qi)) + (μ * (P * Qi)) * (μ * (P * Qi)) = -C := by
  rw [matrix_riccati_mechanical D hD Q Qi P (-(m * C)) μ h1 h2 hμ hQ hP, mul_neg, ← mul_assoc,
    hμm, one_mul]

end

end AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

namespace AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

open AbstractPhysics.AbstractStructure.CoreForms AbstractPhysics.AbstractStructure.Dynamics

section

open Matrix Finset

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- A derivation commutes with the trace. -/
theorem trace_map_derivation (D : R →+ R) (M : Matrix n n R) :
    D (trace M) = trace (M.map D) := by
  rw [trace, map_sum]; rfl

/-- CL-T008. Area response, first order: `Dv = v tr B` for `v = det J`, `DJ = BJ`. -/
theorem area_first_derivative (D : R →+ R) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (J B : Matrix n n R) (hJ : J.map D = B * J) : D J.det = J.det * trace B := by
  rw [det_of_first_order D hD J B hJ, mul_comm]

/-- CL-T008. Area response, second order:
`D²v = ((tr B)² − tr(B²) − tr C) v` for `v = det J`, `DJ = BJ`, `DB + B² = −C`. -/
theorem area_second_derivative (D : R →+ R) (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (J B C : Matrix n n R) (hJ : J.map D = B * J) (hB : B.map D + B * B = -C) :
    D (D J.det) = ((trace B) ^ 2 - trace (B * B) - trace C) * J.det := by
  have hBD : B.map D = -C - B * B := by rw [← hB]; abel
  rw [det_of_first_order D hD J B hJ, hD, trace_map_derivation, hBD,
    det_of_first_order D hD J B hJ, trace_sub, trace_neg]
  ring

/-- CL-T008. At a point where the cross-section is in equilibrium: if `ev` is an evaluation
(a ring homomorphism, "the value at a point") and `B` vanishes there, then
`ev (D²v) = −ev (tr C) · ev v`. Only the value of `B` at the point is assumed to vanish; `B` and
`C` are otherwise arbitrary. -/
theorem area_equilibrium {S : Type*} [CommRing S] (ev : R →+* S) (D : R →+ R)
    (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (J B C : Matrix n n R) (hJ : J.map D = B * J) (hB : B.map D + B * B = -C)
    (h0 : ∀ i j, ev (B i j) = 0) :
    ev (D (D J.det)) = -ev (trace C) * ev J.det := by
  have ht : ev (trace B) = 0 := by
    rw [trace, map_sum]; exact Finset.sum_eq_zero fun i _ => h0 i i
  have ht2 : ev (trace (B * B)) = 0 := by
    rw [trace, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_mul, h0 i j, zero_mul]
  rw [area_second_derivative D hD J B C hJ hB, map_mul, map_sub, map_sub, map_pow, ht, ht2]
  ring

end

end AbstractPhysics.SpacetimePhysics.GravitationalPhenomena
