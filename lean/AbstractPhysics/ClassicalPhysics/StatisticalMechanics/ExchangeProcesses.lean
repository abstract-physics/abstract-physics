import Mathlib

/-!
# Exchange processes

Node of the theory: `ClassicalPhysics.StatisticalMechanics`.
-/

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset Real Filter Topology

/-- strict version of `current_log_nonneg` -/
theorem current_log_eq_zero (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : (a - b) * (Real.log a - Real.log b) = 0) : a = b := by
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · exact Real.log_injOn_pos ha hb (by linarith)

/-- vanishing currents: the ratios are those of the Gibbs weights at `β` -/
theorem gibbs_ratio {ι : Type*} (W : ι → ι → ℝ) (E p : ι → ℝ) (β : ℝ)
    (hW : ∀ i j, 0 < W i j) (hp : ∀ i, 0 < p i)
    (hdb : ∀ i j, Real.log (W i j) - Real.log (W j i) = β * (E j - E i))
    (hc : ∀ i j, W i j * p j = W j i * p i) (i j : ι) :
    Real.log (p i) - Real.log (p j) = β * (E j - E i) := by
  have h := congrArg Real.log (hc i j)
  rw [Real.log_mul (hW i j).ne' (hp j).ne', Real.log_mul (hW j i).ne' (hp i).ne'] at h
  linarith [hdb i j]

theorem split {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (E l : ι → ℝ) (β : ℝ) :
    ∑ i, ∑ j, J i j * (-l i - β * E i) = -(∑ i, (∑ j, J i j) * l i) - β * ∑ i, (∑ j, J i j) * E i := by
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul]; ring

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset Real Filter Topology

variable {ι : Type*} [Fintype ι] (W₁ W₂ : ι → ι → ℝ) (E p : ι → ℝ) (β₁ β₂ : ℝ)

/-- net probability flow into `i` and heat taken up -/
def flow (W : ι → ι → ℝ) (p : ι → ℝ) (i : ι) : ℝ := ∑ j, (W i j * p j - W j i * p i)

def heat (W : ι → ι → ℝ) (E p : ι → ℝ) : ℝ := ∑ i, flow W p i * E i

theorem stationary_total (hst : ∀ i, flow W₁ p i + flow W₂ p i = 0) :
    heat W₁ E p + heat W₂ E p = 0 ∧
    (∑ i, ∑ j, (W₁ i j * p j - W₁ j i * p i) * (-Real.log (p i) - β₁ * E i)
      + ∑ i, ∑ j, (W₂ i j * p j - W₂ j i * p i) * (-Real.log (p i) - β₂ * E i))
      = (β₂ - β₁) * heat W₁ E p := by
  have a : heat W₁ E p + heat W₂ E p = 0 := by
    unfold heat; rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by rw [← add_mul, hst i, zero_mul]
  have b : ∑ i, flow W₁ p i * Real.log (p i) + ∑ i, flow W₂ p i * Real.log (p i) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by rw [← add_mul, hst i, zero_mul]
  refine ⟨a, ?_⟩
  rw [split (fun i j => W₁ i j * p j - W₁ j i * p i) E (fun i => Real.log (p i)) β₁,
    split (fun i j => W₂ i j * p j - W₂ j i * p i) E (fun i => Real.log (p i)) β₂]
  change -(∑ i, flow W₁ p i * Real.log (p i)) - β₁ * heat W₁ E p
    + (-(∑ i, flow W₂ p i * Real.log (p i)) - β₂ * heat W₂ E p) = _
  have : heat W₂ E p = -heat W₁ E p := by linarith
  rw [this]; linarith

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset Real Filter Topology

/-- hypotheses only for nonnegative times -/
theorem positivity_kept' (f f' : ℝ → ℝ) (lam : ℝ) (hc : ContinuousOn f (Set.Ici 0))
    (hf : ∀ t, 0 < t → HasDerivAt f (f' t) t)
    (h : ∀ t, 0 < t → -(lam * f t) ≤ f' t) (t : ℝ) (ht : 0 ≤ t) :
    f 0 * Real.exp (-(lam * t)) ≤ f t := by
  have hd : ∀ s, 0 < s → HasDerivAt (fun s => f s * Real.exp (lam * s))
      (f' s * Real.exp (lam * s) + f s * (Real.exp (lam * s) * lam)) s := fun s hs => by
    have h1 : HasDerivAt (fun s : ℝ => lam * s) lam s := by simpa using (hasDerivAt_id s).const_mul lam
    exact (hf s hs).mul h1.exp
  have hm : MonotoneOn (fun s => f s * Real.exp (lam * s)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact hc.mul (by fun_prop)
    · intro s hs; rw [interior_Ici] at hs; exact (hd s hs).differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Ici] at hs
      rw [(hd s hs).deriv]
      nlinarith [mul_nonneg (by linarith [h s hs] : (0:ℝ) ≤ f' s + lam * f s) (Real.exp_pos (lam * s)).le]
  have h0 := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  exact h0

/-- the actual two-level solution (a = 1, b = 1, p₀ = 0) violates the all-times hypothesis of
`PhaseOne.positivity_kept` with the escape rate `λ = b = 1`. -/
theorem all_times_hypothesis_fails :
    let f : ℝ → ℝ := fun s => 1 / 2 + (1 - 1 / 2) * Real.exp (-(2 * s))
    ¬ ∀ t, -(1 * f t) ≤ 1 * (1 - f t) - 1 * f t := by
  intro f h
  have h1 : -(1 * (1 / 2 + (1 - 1 / 2) * Real.exp (-(2 * (-1 : ℝ)))))
      ≤ 1 * (1 - (1 / 2 + (1 - 1 / 2) * Real.exp (-(2 * (-1 : ℝ)))))
        - 1 * (1 / 2 + (1 - 1 / 2) * Real.exp (-(2 * (-1 : ℝ)))) := h (-1)
  have h2 : (1:ℝ) < Real.exp (-(2 * (-1 : ℝ))) := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
  generalize Real.exp (-(2 * (-1 : ℝ))) = x at h1 h2
  linarith

/-- entropy rate as a derivative -/
theorem entropy_rate {ι : Type*} [Fintype ι] (p : ι → ℝ → ℝ) (d : ι → ℝ) (t : ℝ) (hp : ∀ i, 0 < p i t)
    (hd : ∀ i, HasDerivAt (p i) (d i) t) (h0 : ∑ i, d i = 0) :
    HasDerivAt (fun s => -∑ i, p i s * Real.log (p i s)) (-∑ i, d i * Real.log (p i t)) t := by
  have h : ∀ i, HasDerivAt (fun s => p i s * Real.log (p i s)) (d i * Real.log (p i t) + d i) t := by
    intro i
    convert (hd i).mul ((hd i).log (hp i).ne') using 1
    field_simp [(hp i).ne']
  have := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h i).neg
  rw [Finset.sum_add_distrib, h0, add_zero] at this
  exact this

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset Real Filter Topology

open Finset Real Filter Topology

/-- G4. Equality in `current_log_nonneg`. -/
theorem current_log_eq_zero_iff (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (a - b) * (Real.log a - Real.log b) = 0 ↔ a = b := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · linarith
    · exact Real.log_injOn_pos (Set.mem_Ioi.mpr ha) (Set.mem_Ioi.mpr hb) (by linarith)
  · intro h; rw [h]; ring

/-- G6. The hypotheses of `entropy_production_nonneg` are satisfiable for every `E`, `β`. -/
theorem detailed_balance_rates_exist {ι : Type*} (E : ι → ℝ) (β : ℝ) :
    ∃ W : ι → ι → ℝ, (∀ i j, 0 < W i j) ∧
      ∀ i j, Real.log (W i j) - Real.log (W j i) = β * (E j - E i) :=
  ⟨fun i j => Real.exp (β * (E j - E i) / 2), fun _ _ => Real.exp_pos _, fun i j => by
    rw [Real.log_exp, Real.log_exp]; ring⟩

/-- G9. A contact rule derived instead of assumed. A joint step on (system × reservoir) with a
symmetric kernel `T` that conserves the total energy, the reservoir being in its Gibbs weights at `β`
and uncorrelated with the system before the step, induces on the system a kernel
`M i j = ∑ r s, T (i, s) (j, r) e^{-β ε_r}` (from `j` to `i`) which is in detailed balance at `β`. -/
theorem reduced_kernel_detailed_balance {ι ρ : Type*} [Fintype ρ]
    (T : ι × ρ → ι × ρ → ℝ) (E : ι → ℝ) (ε : ρ → ℝ) (β : ℝ)
    (hsym : ∀ x y, T x y = T y x)
    (hcons : ∀ x y, T x y ≠ 0 → E x.1 + ε x.2 = E y.1 + ε y.2) (i j : ι) :
    (∑ r, ∑ s, T (i, s) (j, r) * Real.exp (-(β * ε r))) * Real.exp (-(β * E j))
      = (∑ r, ∑ s, T (j, s) (i, r) * Real.exp (-(β * ε r))) * Real.exp (-(β * E i)) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (f := fun r s => T (j, s) (i, r) * Real.exp (-(β * ε r)) * Real.exp (-(β * E i)))]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases h : T (i, s) (j, r) = 0
  · rw [hsym (j, r) (i, s), h]; ring
  · have hE := hcons _ _ h
    simp only at hE
    rw [hsym (j, r) (i, s), mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    have : β * (E i + ε s) = β * (E j + ε r) := by rw [hE]
    linarith

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset Real Filter Topology

open Finset Real Filter Topology

open Real

/-- G10. `positivity_kept` with the hypotheses on `t ≥ 0` only (the form that a solution of the model
satisfies; the all-times hypothesis of `PhaseOne.positivity_kept` fails for it at negative times). -/
theorem positivity_kept_forward (f f' : ℝ → ℝ) (lam : ℝ) (hf : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t)
    (h : ∀ t, 0 ≤ t → -(lam * f t) ≤ f' t) (t : ℝ) (ht : 0 ≤ t) : f 0 * Real.exp (-(lam * t)) ≤ f t := by
  have hg : ∀ s, 0 ≤ s → HasDerivAt (fun s => f s * Real.exp (lam * s))
      (f' s * Real.exp (lam * s) + f s * (Real.exp (lam * s) * lam)) s := by
    intro s hs
    have h1 : HasDerivAt (fun s : ℝ => lam * s) lam s := by simpa using (hasDerivAt_id s).const_mul lam
    exact (hf s hs).mul h1.exp
  have hmono : MonotoneOn (fun s => f s * Real.exp (lam * s)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s hs => (hg s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      exact (hg s (le_of_lt hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hg s (le_of_lt hs)).deriv]
      have hE : 0 < Real.exp (lam * s) := Real.exp_pos _
      have := h s (le_of_lt hs)
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ f' s + lam * f s) hE.le]
  have h0 := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  simp only [mul_zero, Real.exp_zero, mul_one] at h0
  have hE : 0 < Real.exp (lam * t) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hE]
  exact h0

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset Real Filter Topology

theorem current_log_nonneg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 ≤ (a - b) * (Real.log a - Real.log b) := by
  rcases le_total a b with h | h
  · have : Real.log a ≤ Real.log b := Real.log_le_log ha h
    nlinarith
  · have : Real.log b ≤ Real.log a := Real.log_le_log hb h
    nlinarith

theorem antisymmetric_sum_half {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (hJ : ∀ i j, J j i = -J i j)
    (φ : ι → ℝ) :
    ∑ i, ∑ j, J i j * φ i = (1 / 2) * ∑ i, ∑ j, J i j * (φ i - φ j) := by
  have h2 : ∑ i, ∑ j, J i j * φ j = -∑ i, ∑ j, J i j * φ i := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hJ i j]; ring
  have h3 : ∑ i, ∑ j, J i j * (φ i - φ j) = ∑ i, ∑ j, J i j * φ i - ∑ i, ∑ j, J i j * φ j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h3, h2]; ring

/-- Rates `W i j` (from `j` to `i`) in detailed balance at `β` for the energies `E`:
`log W i j − log W j i = β (E j − E i)`. With `J i j = W i j p j − W j i p i` the rate of a
probability is `∑ j, J i j`; the rate of the entropy is `−∑ i (∑ j J i j) log p i` and the rate of the
heat taken up is `∑ i (∑ j J i j) E i`. Their combination `Ṡ − β Q̇` is nonnegative. -/
theorem entropy_production_nonneg {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (E p : ι → ℝ) (β : ℝ)
    (hW : ∀ i j, 0 < W i j) (hp : ∀ i, 0 < p i)
    (hdb : ∀ i j, Real.log (W i j) - Real.log (W j i) = β * (E j - E i)) :
    0 ≤ ∑ i, ∑ j, (W i j * p j - W j i * p i) * (-Real.log (p i) - β * E i) := by
  rw [antisymmetric_sum_half (fun i j => W i j * p j - W j i * p i) (fun i j => by ring)]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  have h := current_log_nonneg (W i j * p j) (W j i * p i) (mul_pos (hW i j) (hp j)) (mul_pos (hW j i) (hp i))
  rw [Real.log_mul (hW i j).ne' (hp j).ne', Real.log_mul (hW j i).ne' (hp i).ne'] at h
  have e : (-Real.log (p i) - β * E i) - (-Real.log (p j) - β * E j)
      = Real.log (W i j) + Real.log (p j) - (Real.log (W j i) + Real.log (p i)) := by
    have := hdb i j
    linarith
  rw [e]; exact h

theorem two_reservoir_entropy_production_nonneg {ι : Type*} [Fintype ι] (W₁ W₂ : ι → ι → ℝ)
    (E p : ι → ℝ) (β₁ β₂ : ℝ) (hW₁ : ∀ i j, 0 < W₁ i j) (hW₂ : ∀ i j, 0 < W₂ i j) (hp : ∀ i, 0 < p i)
    (hdb₁ : ∀ i j, Real.log (W₁ i j) - Real.log (W₁ j i) = β₁ * (E j - E i))
    (hdb₂ : ∀ i j, Real.log (W₂ i j) - Real.log (W₂ j i) = β₂ * (E j - E i)) :
    0 ≤ ∑ i, ∑ j, (W₁ i j * p j - W₁ j i * p i) * (-Real.log (p i) - β₁ * E i)
      + ∑ i, ∑ j, (W₂ i j * p j - W₂ j i * p i) * (-Real.log (p i) - β₂ * E i) :=
  add_nonneg (entropy_production_nonneg W₁ E p β₁ hW₁ hp hdb₁)
    (entropy_production_nonneg W₂ E p β₂ hW₂ hp hdb₂)

/-- Two levels with gap `Δ`, reservoirs `r = 1, 2` with upward rates `a_r = b_r e^{−β_r Δ}` and
downward rates `b_r`. With the stationary occupation `p₁ = (a₁ + a₂)/(a₁ + a₂ + b₁ + b₂)` of the upper
level, the heat taken from the first reservoir per unit time is
`Δ b₁ b₂ (e^{−β₁Δ} − e^{−β₂Δ}) / (a₁ + a₂ + b₁ + b₂)`. -/
theorem two_level_heat_current (Δ b₁ b₂ β₁ β₂ : ℝ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    let a₁ := b₁ * Real.exp (-(β₁ * Δ))
    let a₂ := b₂ * Real.exp (-(β₂ * Δ))
    let p₁ := (a₁ + a₂) / (a₁ + a₂ + b₁ + b₂)
    Δ * (a₁ * (1 - p₁) - b₁ * p₁)
      = Δ * b₁ * b₂ * (Real.exp (-(β₁ * Δ)) - Real.exp (-(β₂ * Δ))) / (a₁ + a₂ + b₁ + b₂) := by
  intro a₁ a₂ p₁
  have hs : 0 < a₁ + a₂ + b₁ + b₂ := by
    have h1 : 0 < a₁ := mul_pos hb₁ (Real.exp_pos _)
    have h2 : 0 < a₂ := mul_pos hb₂ (Real.exp_pos _)
    linarith
  simp only [p₁, a₁, a₂] at hs ⊢
  field_simp
  ring

theorem heat_flows_from_hot_to_cold (Δ β₁ β₂ : ℝ) (hΔ : 0 < Δ) (h : β₁ ≤ β₂) :
    0 ≤ Real.exp (-(β₁ * Δ)) - Real.exp (-(β₂ * Δ)) := by
  have : Real.exp (-(β₂ * Δ)) ≤ Real.exp (-(β₁ * Δ)) := Real.exp_le_exp.mpr (by nlinarith)
  linarith

theorem no_flow_iff_equal_temperatures (Δ β₁ β₂ : ℝ) (hΔ : 0 < Δ) :
    Real.exp (-(β₁ * Δ)) - Real.exp (-(β₂ * Δ)) = 0 ↔ β₁ = β₂ := by
  constructor
  · intro h
    have h1 : Real.exp (-(β₁ * Δ)) = Real.exp (-(β₂ * Δ)) := by linarith
    have h2 := Real.exp_injective h1
    have h3 : β₁ * Δ = β₂ * Δ := by linarith
    exact mul_right_cancel₀ hΔ.ne' h3
  · intro h; rw [h]; ring

/-- `ṗ = a (1 − p) − b p` is solved by `p(t) = π + (p₀ − π) e^{−(a+b)t}` with `π = a/(a+b)`. -/
theorem two_level_relaxation (a b p₀ : ℝ) (hab : 0 < a + b) (t : ℝ) :
    HasDerivAt (fun s : ℝ => a / (a + b) + (p₀ - a / (a + b)) * Real.exp (-((a + b) * s)))
      (a * (1 - (a / (a + b) + (p₀ - a / (a + b)) * Real.exp (-((a + b) * t))))
        - b * (a / (a + b) + (p₀ - a / (a + b)) * Real.exp (-((a + b) * t)))) t := by
  have h1 : HasDerivAt (fun s : ℝ => -((a + b) * s)) (-(a + b)) t := by
    have := ((hasDerivAt_id t).const_mul (a + b)).neg
    have e : (fun s : ℝ => -((a + b) * s)) = -fun y : ℝ => (a + b) * y := rfl
    rw [e]
    simpa using this
  have h2 := ((h1.exp).const_mul (p₀ - a / (a + b))).const_add (a / (a + b))
  convert h2 using 1
  field_simp
  ring

theorem excited_weight_vanishes (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun β : ℝ => Real.exp (-(β * δ))) atTop (𝓝 0) := by
  have h : Tendsto (fun β : ℝ => -(β * δ)) atTop atBot := by
    apply Filter.tendsto_neg_atTop_atBot.comp
    exact Filter.Tendsto.atTop_mul_const hδ tendsto_id
  exact Real.tendsto_exp_atBot.comp h

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset Real Filter Topology

/-- equality in statement 2: zero production forces every current to vanish -/
theorem currents_vanish {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (E p : ι → ℝ) (β : ℝ)
    (hW : ∀ i j, 0 < W i j) (hp : ∀ i, 0 < p i)
    (hdb : ∀ i j, Real.log (W i j) - Real.log (W j i) = β * (E j - E i))
    (h0 : ∑ i, ∑ j, (W i j * p j - W j i * p i) * (-Real.log (p i) - β * E i) = 0) :
    ∀ i j, W i j * p j = W j i * p i := by
  rw [AbstractPhysics.ClassicalPhysics.StatisticalMechanics.antisymmetric_sum_half (fun i j => W i j * p j - W j i * p i) (fun i j => by ring)] at h0
  have key : ∀ i j, (W i j * p j - W j i * p i) * ((-Real.log (p i) - β * E i) - (-Real.log (p j) - β * E j))
      = (W i j * p j - W j i * p i) * (Real.log (W i j * p j) - Real.log (W j i * p i)) := by
    intro i j
    rw [Real.log_mul (hW i j).ne' (hp j).ne', Real.log_mul (hW j i).ne' (hp i).ne']
    congr 1
    linarith [hdb i j]
  simp only [key] at h0
  have nn : ∀ i j, 0 ≤ (W i j * p j - W j i * p i) * (Real.log (W i j * p j) - Real.log (W j i * p i)) :=
    fun i j => AbstractPhysics.ClassicalPhysics.StatisticalMechanics.current_log_nonneg _ _ (mul_pos (hW i j) (hp j)) (mul_pos (hW j i) (hp i))
  have h1 : ∑ i, ∑ j, (W i j * p j - W j i * p i) * (Real.log (W i j * p j) - Real.log (W j i * p i)) = 0 := by
    linarith
  intro i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => nn i j)).mp h1 i (mem_univ i)
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp h2 j (mem_univ j)
  exact current_log_eq_zero _ _ (mul_pos (hW i j) (hp j)) (mul_pos (hW j i) (hp i)) h3

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset Real Filter Topology

variable {ι : Type*} [Fintype ι] (W₁ W₂ : ι → ι → ℝ) (E p : ι → ℝ) (β₁ β₂ : ℝ)

/-- any number of levels: direction of the heat -/
theorem stationary_heat_direction (h₁ : ∀ i j, 0 < W₁ i j) (h₂ : ∀ i j, 0 < W₂ i j) (hp : ∀ i, 0 < p i)
    (d₁ : ∀ i j, Real.log (W₁ i j) - Real.log (W₁ j i) = β₁ * (E j - E i))
    (d₂ : ∀ i j, Real.log (W₂ i j) - Real.log (W₂ j i) = β₂ * (E j - E i))
    (hst : ∀ i, flow W₁ p i + flow W₂ p i = 0) : 0 ≤ (β₂ - β₁) * heat W₁ E p := by
  rw [← (stationary_total W₁ W₂ E p β₁ β₂ hst).2]
  exact AbstractPhysics.ClassicalPhysics.StatisticalMechanics.two_reservoir_entropy_production_nonneg W₁ W₂ E p β₁ β₂ h₁ h₂ hp d₁ d₂

/-- any number of levels, not all equal: no heat flows in the stationary state iff `β₁ = β₂` -/
theorem stationary_no_heat_iff (h₁ : ∀ i j, 0 < W₁ i j) (h₂ : ∀ i j, 0 < W₂ i j) (hp : ∀ i, 0 < p i)
    (d₁ : ∀ i j, Real.log (W₁ i j) - Real.log (W₁ j i) = β₁ * (E j - E i))
    (d₂ : ∀ i j, Real.log (W₂ i j) - Real.log (W₂ j i) = β₂ * (E j - E i))
    (hst : ∀ i, flow W₁ p i + flow W₂ p i = 0) (hE : ∃ i j, E i ≠ E j) :
    heat W₁ E p = 0 ↔ β₁ = β₂ := by
  have ht := (stationary_total W₁ W₂ E p β₁ β₂ hst).2
  have n₁ := AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_production_nonneg W₁ E p β₁ h₁ hp d₁
  have n₂ := AbstractPhysics.ClassicalPhysics.StatisticalMechanics.entropy_production_nonneg W₂ E p β₂ h₂ hp d₂
  constructor
  · intro h
    rw [h, mul_zero] at ht
    have c₁ := currents_vanish W₁ E p β₁ h₁ hp d₁ (by linarith)
    have c₂ := currents_vanish W₂ E p β₂ h₂ hp d₂ (by linarith)
    obtain ⟨i, j, hij⟩ := hE
    have r₁ := gibbs_ratio W₁ E p β₁ h₁ hp d₁ c₁ i j
    have r₂ := gibbs_ratio W₂ E p β₂ h₂ hp d₂ c₂ i j
    exact mul_right_cancel₀ (sub_ne_zero.mpr (Ne.symm hij)) (r₁.symm.trans r₂)
  · intro h
    rw [h, sub_self, zero_mul] at ht
    have c₁ := currents_vanish W₁ E p β₁ h₁ hp d₁ (by rw [h] at n₁ ⊢; linarith)
    unfold heat flow
    exact Finset.sum_eq_zero fun i _ => by
      rw [Finset.sum_eq_zero fun j _ => by rw [c₁ i j, sub_self], zero_mul]

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics

namespace AbstractPhysics.ClassicalPhysics.StatisticalMechanics

section

open Finset Real Filter Topology

open Finset Real Filter Topology

/-- G5. Equality in `entropy_production_nonneg`: the entropy production vanishes exactly when every
current vanishes (which with detailed balance says `p` is proportional to the Gibbs weights). -/
theorem entropy_production_eq_zero_iff {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (E p : ι → ℝ) (β : ℝ)
    (hW : ∀ i j, 0 < W i j) (hp : ∀ i, 0 < p i)
    (hdb : ∀ i j, Real.log (W i j) - Real.log (W j i) = β * (E j - E i)) :
    ∑ i, ∑ j, (W i j * p j - W j i * p i) * (-Real.log (p i) - β * E i) = 0
      ↔ ∀ i j, W i j * p j = W j i * p i := by
  rw [antisymmetric_sum_half (fun i j => W i j * p j - W j i * p i) (fun i j => by ring)]
  have term : ∀ i j, (W i j * p j - W j i * p i) * ((-Real.log (p i) - β * E i) - (-Real.log (p j) - β * E j))
      = (W i j * p j - W j i * p i) * (Real.log (W i j * p j) - Real.log (W j i * p i)) := by
    intro i j
    rw [Real.log_mul (hW i j).ne' (hp j).ne', Real.log_mul (hW j i).ne' (hp i).ne']
    have := hdb i j
    congr 1; linarith
  have nn : ∀ i j, 0 ≤ (W i j * p j - W j i * p i) * ((-Real.log (p i) - β * E i) - (-Real.log (p j) - β * E j)) := by
    intro i j; rw [term]
    exact current_log_nonneg _ _ (mul_pos (hW i j) (hp j)) (mul_pos (hW j i) (hp i))
  constructor
  · intro h i j
    have h2 : ∑ i, ∑ j, (W i j * p j - W j i * p i) * ((-Real.log (p i) - β * E i) - (-Real.log (p j) - β * E j)) = 0 := by
      have := h; linarith
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => nn i j)).mp h2 i (mem_univ i)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp h3 j (mem_univ j)
    rw [term] at h4
    exact (current_log_eq_zero_iff _ _ (mul_pos (hW i j) (hp j)) (mul_pos (hW j i) (hp i))).mp h4
  · intro h
    have : ∑ i, ∑ j, (W i j * p j - W j i * p i) * ((-Real.log (p i) - β * E i) - (-Real.log (p j) - β * E j)) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by rw [h i j]; ring
    rw [this]; ring

/-- G7. The two-level contact, with the current itself: the occupation is stationary, the heat taken
from reservoir 1 has the sign of `β₂ − β₁`, and it vanishes exactly at equal temperatures. -/
theorem two_level_contact (Δ b₁ b₂ β₁ β₂ : ℝ) (hΔ : 0 < Δ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    let a₁ := b₁ * Real.exp (-(β₁ * Δ))
    let a₂ := b₂ * Real.exp (-(β₂ * Δ))
    let p₁ := (a₁ + a₂) / (a₁ + a₂ + b₁ + b₂)
    let Q₁ := Δ * (a₁ * (1 - p₁) - b₁ * p₁)
    (a₁ + a₂) * (1 - p₁) - (b₁ + b₂) * p₁ = 0 ∧ 0 ≤ (β₂ - β₁) * Q₁ ∧ (Q₁ = 0 ↔ β₁ = β₂) := by
  intro a₁ a₂ p₁ Q₁
  have ha₁ : 0 < a₁ := mul_pos hb₁ (Real.exp_pos _)
  have ha₂ : 0 < a₂ := mul_pos hb₂ (Real.exp_pos _)
  have hs : 0 < a₁ + a₂ + b₁ + b₂ := by linarith
  have hQ : Q₁ = Δ * b₁ * b₂ * (Real.exp (-(β₁ * Δ)) - Real.exp (-(β₂ * Δ))) / (a₁ + a₂ + b₁ + b₂) :=
    two_level_heat_current Δ b₁ b₂ β₁ β₂ hb₁ hb₂
  have hc : 0 < Δ * b₁ * b₂ / (a₁ + a₂ + b₁ + b₂) := by positivity
  have hQ' : Q₁ = (Δ * b₁ * b₂ / (a₁ + a₂ + b₁ + b₂)) * (Real.exp (-(β₁ * Δ)) - Real.exp (-(β₂ * Δ))) := by
    rw [hQ]; ring
  refine ⟨?_, ?_, ?_⟩
  · simp only [p₁]; field_simp; ring
  · rw [hQ']
    rcases le_total β₁ β₂ with h | h
    · have := heat_flows_from_hot_to_cold Δ β₁ β₂ hΔ h
      have h3 : 0 ≤ β₂ - β₁ := by linarith
      positivity
    · have := heat_flows_from_hot_to_cold Δ β₂ β₁ hΔ h
      have h3 : 0 ≤ β₁ - β₂ := by linarith
      nlinarith [mul_nonneg h3 (mul_nonneg hc.le this)]
  · rw [hQ', mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h hc.ne'
      · exact (no_flow_iff_equal_temperatures Δ β₁ β₂ hΔ).mp h
    · intro h; right; exact (no_flow_iff_equal_temperatures Δ β₁ β₂ hΔ).mpr h

/-- G8. The two-level relaxation tends to its Gibbs weight. -/
theorem two_level_relaxation_tendsto (a b p₀ : ℝ) (hab : 0 < a + b) :
    Tendsto (fun s : ℝ => a / (a + b) + (p₀ - a / (a + b)) * Real.exp (-((a + b) * s))) atTop
      (𝓝 (a / (a + b))) := by
  have h : Tendsto (fun s : ℝ => Real.exp (-((a + b) * s))) atTop (𝓝 0) := by
    have := excited_weight_vanishes (a + b) hab
    refine this.congr fun s => by rw [mul_comm]
  have := (h.const_mul (p₀ - a / (a + b))).const_add (a / (a + b))
  simpa using this

end

end AbstractPhysics.ClassicalPhysics.StatisticalMechanics
