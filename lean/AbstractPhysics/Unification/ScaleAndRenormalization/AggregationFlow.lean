import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Aggregation flow

Node of the theory: `Unification.ScaleAndRenormalization`.
-/

namespace AbstractPhysics.Unification.ScaleAndRenormalization

section

open Finset Matrix

variable {Ω X Y Z : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- §6. Aggregation along a map `π` (sum of the weights of the finer states over each coarser
state): two steps `Ω → X → Z` give the same as the single step `Ω → Z`. With weights `ν·W`
this is `𝒜₃₂ 𝒜₂₁ W₁ = 𝒜₃₁ W₁`; with `O = 1` it is the preservation of normalization. -/
theorem tower_property (π₂ : Ω → X) (π₃ : X → Z) (f : Ω → ℝ) (z : Z) :
    ∑ x with π₃ x = z, ∑ ω with π₂ ω = x, f ω = ∑ ω with π₃ (π₂ ω) = z, f ω := by
  classical
  have h : ∀ x, ∑ ω with π₂ ω = x, f ω = ∑ ω, if π₂ ω = x then f ω else 0 := fun x =>
    (Finset.sum_filter _ _)
  simp_rw [h, Finset.sum_filter]
  have e : ∀ a : X, (if π₃ a = z then ∑ ω, if π₂ ω = a then f ω else 0 else 0)
      = ∑ ω, if π₂ ω = a ∧ π₃ a = z then f ω else 0 := by
    intro a
    by_cases ha : π₃ a = z <;> simp [ha]
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (π₂ ω)]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- §8.2: relative entropy is non-negative. For `p ≥ 0`, `r > 0` with equal totals:
`Σ p ln(p/r) ≥ 0` (from `x ln x - x + 1 ≥ 0`). -/
theorem kl_nonneg (p r : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hr : ∀ ω, 0 < r ω)
    (hsum : ∑ ω, p ω = ∑ ω, r ω) : 0 ≤ ∑ ω, p ω * Real.log (p ω / r ω) := by
  have key : ∀ ω, p ω - r ω ≤ p ω * Real.log (p ω / r ω) := by
    intro ω
    rcases (hp ω).eq_or_lt with h | h
    · rw [← h]; simp; exact (hr ω).le
    · have hx : 0 < r ω / p ω := div_pos (hr ω) h
      have := Real.log_le_sub_one_of_pos hx
      have e : Real.log (r ω / p ω) = -Real.log (p ω / r ω) := by
        rw [← Real.log_inv, inv_div]
      rw [e] at this
      have h2 : p ω * (-Real.log (p ω / r ω)) ≤ p ω * (r ω / p ω - 1) :=
        mul_le_mul_of_nonneg_left this h.le
      have h3 : p ω * (r ω / p ω - 1) = r ω - p ω := by field_simp
      linarith
  calc (0 : ℝ) = ∑ ω, (p ω - r ω) := by rw [Finset.sum_sub_distrib, hsum, sub_self]
    _ ≤ ∑ ω, p ω * Real.log (p ω / r ω) := Finset.sum_le_sum fun ω _ => key ω

/-- §8.2. For reference weights `q > 0` on a non-empty finite set (not assumed normalized), a
real readout `V`, `Z = Σ q e^{-V}` and `p_* = q e^{-V} / Z`:
(i) `p_*` is a law: `Σ p_* = 1`;
(ii) for every law `p ≥ 0` with total one, `E_P V + D(P‖Q) = D(P‖P_*) - ln Z`, hence
`-ln Z ≤ E_P V + D(P‖Q)`;
(iii) the value at `P_*` is `-ln Z`. -/
theorem gibbs_variational_identity [Nonempty Ω] (q V : Ω → ℝ) (hq : ∀ ω, 0 < q ω) :
    let Zf := ∑ ω, q ω * Real.exp (-V ω)
    let pstar := fun ω => q ω * Real.exp (-V ω) / Zf
    (∑ ω, pstar ω = 1) ∧
    (∀ p : Ω → ℝ, (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 →
      (∑ ω, p ω * (V ω + Real.log (p ω / q ω))
        = ∑ ω, p ω * Real.log (p ω / pstar ω) - Real.log Zf) ∧
      -Real.log Zf ≤ ∑ ω, p ω * (V ω + Real.log (p ω / q ω))) ∧
    (∑ ω, pstar ω * (V ω + Real.log (pstar ω / q ω)) = -Real.log Zf) := by
  intro Zf pstar
  have hterm : ∀ ω, 0 < q ω * Real.exp (-V ω) := fun ω => mul_pos (hq ω) (Real.exp_pos _)
  have hZ : 0 < Zf := Finset.sum_pos (fun ω _ => hterm ω) Finset.univ_nonempty
  have hps : ∀ ω, 0 < pstar ω := fun ω => div_pos (hterm ω) hZ
  have hsumstar : ∑ ω, pstar ω = 1 := by
    simp only [pstar]
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have hident : ∀ p : Ω → ℝ, (∀ ω, 0 ≤ p ω) → ∑ ω, p ω = 1 →
      ∑ ω, p ω * (V ω + Real.log (p ω / q ω))
        = ∑ ω, p ω * Real.log (p ω / pstar ω) - Real.log Zf := by
    intro p hp hsum
    have e : ∀ ω, p ω * Real.log (p ω / pstar ω)
        = p ω * (V ω + Real.log (p ω / q ω)) + p ω * Real.log Zf := by
      intro ω
      rcases (hp ω).eq_or_lt with h | h
      · rw [← h]; simp
      · have : p ω / pstar ω = (p ω / q ω) * Real.exp (V ω) * Zf := by
          simp only [pstar]
          rw [Real.exp_neg]
          field_simp
        rw [this, Real.log_mul (mul_pos (div_pos h (hq ω)) (Real.exp_pos _)).ne' hZ.ne',
          Real.log_mul (div_pos h (hq ω)).ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
    simp_rw [e]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum]
    ring
  refine ⟨hsumstar, fun p hp hsum => ⟨hident p hp hsum, ?_⟩, ?_⟩
  · rw [hident p hp hsum]
    have := kl_nonneg p pstar hp hps (by rw [hsum, hsumstar])
    linarith
  · rw [hident pstar (fun ω => (hps ω).le) hsumstar]
    have : ∀ ω, pstar ω * Real.log (pstar ω / pstar ω) = 0 := by
      intro ω
      rw [div_self (hps ω).ne', Real.log_one, mul_zero]
    simp [this]

/-- §9. The finite renormalization map of a kernel `T` with positive entries:
`(𝓡 S)(x) = -ln Σ_y T(x, y) e^{-S(y)}`. -/
noncomputable def rgMap (T : Matrix X Y ℝ) (S : Y → ℝ) : X → ℝ :=
  fun x => -Real.log (∑ y, T x y * Real.exp (-S y))

/-- §9: `𝓡₃₂(𝓡₂₁ S) = 𝓡₃₁ S` for consistent kernels `T₃₁ = T₃₂ T₂₁` (positive entries of
`T₂₁`, and at least one state `Y`). -/
theorem finite_rg_composition [Nonempty Y] (T₂₁ : Matrix X Y ℝ) (T₃₂ : Matrix Z X ℝ)
    (hpos : ∀ x y, 0 < T₂₁ x y) (S : Y → ℝ) :
    rgMap T₃₂ (rgMap T₂₁ S) = rgMap (T₃₂ * T₂₁) S := by
  funext z
  simp only [rgMap, neg_neg]
  refine congrArg (fun t => -Real.log t) ?_
  have hp : ∀ x, 0 < ∑ y, T₂₁ x y * Real.exp (-S y) := fun x =>
    Finset.sum_pos (fun y _ => mul_pos (hpos x y) (Real.exp_pos _)) Finset.univ_nonempty
  have h : ∀ x, Real.exp (Real.log (∑ y, T₂₁ x y * Real.exp (-S y)))
      = ∑ y, T₂₁ x y * Real.exp (-S y) := fun x => Real.exp_log (hp x)
  have lhs : ∀ x, T₃₂ z x * ∑ y, T₂₁ x y * Real.exp (-S y)
      = ∑ y, T₃₂ z x * T₂₁ x y * Real.exp (-S y) := by
    intro x
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp_rw [h, lhs, Matrix.mul_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- §10.1, finite states. Let the aggregation over a scale step `h` be a matrix `T h` with
`T 0 = 1` and entrywise derivative `L` at `0` (the generator). For `W = e^{-S}`:
`d/dh [-ln (T_h W)(x)] at 0 equals -e^{S(x)} (L W)(x)`. -/
theorem generator_equation_finite (T : ℝ → Matrix X X ℝ) (L : Matrix X X ℝ) (hT0 : T 0 = 1)
    (hT : ∀ x y, HasDerivAt (fun h => T h x y) (L x y) 0) (S : X → ℝ) (x : X) :
    HasDerivAt (fun h => -Real.log (∑ y, T h x y * Real.exp (-S y)))
      (-(Real.exp (S x) * ∑ y, L x y * Real.exp (-S y))) 0 := by
  have hsum : HasDerivAt (fun h => ∑ y, T h x y * Real.exp (-S y))
      (∑ y, L x y * Real.exp (-S y)) 0 :=
    HasDerivAt.fun_sum fun y _ => (hT x y).mul_const _
  have h0 : ∑ y, T 0 x y * Real.exp (-S y) = Real.exp (-S x) := by
    rw [hT0]
    simp [Matrix.one_apply]
  have hne : (fun h => ∑ y, T h x y * Real.exp (-S y)) 0 ≠ 0 := by
    simp only [h0]; exact (Real.exp_pos _).ne'
  have := (hsum.log hne).neg
  convert this using 1
  simp only [h0]
  rw [Real.exp_neg]
  field_simp

/-- The variance decomposition along an aggregation map `π : Ω → X` (for weights `p`; the
statement needs no sign condition on them).
With `w(x) = Σ_{π ω = x} p ω`, `m(x)` any numbers with `m(x) w(x) = Σ_{π ω = x} p ω f ω`
(the conditional means) and any `μ`:
`Σ p (f - μ)² = Σ p (f - m∘π)² + Σ_x w(x) (m(x) - μ)²`. -/
theorem total_variance_decomposition (π : Ω → X) (p f : Ω → ℝ) (m : X → ℝ) (μ : ℝ)
    (hm : ∀ x, m x * ∑ ω with π ω = x, p ω = ∑ ω with π ω = x, p ω * f ω) :
    ∑ ω, p ω * (f ω - μ) ^ 2
      = ∑ ω, p ω * (f ω - m (π ω)) ^ 2 + ∑ x, (∑ ω with π ω = x, p ω) * (m x - μ) ^ 2 := by
  classical
  have fib : ∀ g : Ω → ℝ, ∑ ω, g ω = ∑ x, ∑ ω with π ω = x, g ω := fun g =>
    (Finset.sum_fiberwise Finset.univ π g).symm
  rw [fib (fun ω => p ω * (f ω - μ) ^ 2), fib (fun ω => p ω * (f ω - m (π ω)) ^ 2),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : ∀ ω ∈ Finset.univ.filter (fun ω => π ω = x), π ω = x := fun ω hω =>
    (Finset.mem_filter.1 hω).2
  have e1 : ∑ ω with π ω = x, p ω * (f ω - m (π ω)) ^ 2
      = ∑ ω with π ω = x, p ω * (f ω - m x) ^ 2 :=
    Finset.sum_congr rfl fun ω hω => by rw [hx ω hω]
  rw [e1]
  have expand : ∀ ω, p ω * (f ω - μ) ^ 2
      = p ω * (f ω - m x) ^ 2 + 2 * (m x - μ) * (p ω * f ω - m x * p ω)
        + p ω * (m x - μ) ^ 2 := fun ω => by ring
  simp_rw [expand]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← hm x, sub_self, mul_zero, add_zero, ← Finset.sum_mul]

end

end AbstractPhysics.Unification.ScaleAndRenormalization
