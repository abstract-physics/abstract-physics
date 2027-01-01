import Mathlib

/-!
# Mode partition

Node of the theory: `QuantumPhysics.QuantumStatisticalMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

section

open Finset Real Filter Topology

/-- many-body partition function of infinitely many modes: the product converges -/
theorem infinite_modes (x : ℕ → ℝ) (hs : Summable fun j => Real.exp (-(x j))) :
    Multipliable fun j => 1 - Real.exp (-(x j)) := by
  have := Real.multipliable_one_add_of_summable (f := fun j => -Real.exp (-(x j))) (by simpa using hs.neg)
  simpa [sub_eq_add_neg] using this

/-- differentiation under the sum for any nonnegative energies with summable Gibbs weights -/
theorem hasDerivAt_partition {κ : Type*} (E : κ → ℝ) (hE : ∀ k, 0 ≤ E k)
    (hs : ∀ b : ℝ, 0 < b → Summable fun k => Real.exp (-(b * E k))) (β : ℝ) (hβ : 0 < β) :
    HasDerivAt (fun b : ℝ => ∑' k, Real.exp (-(b * E k))) (∑' k, -(E k) * Real.exp (-(β * E k))) β := by
  have hu : Summable fun k => (4 / β) * Real.exp (-(β / 4 * E k)) := (hs (β / 4) (by positivity)).mul_left _
  refine hasDerivAt_tsum_of_isPreconnected (g := fun k (b : ℝ) => Real.exp (-(b * E k)))
    (g' := fun k (b : ℝ) => -(E k) * Real.exp (-(b * E k)))
    hu isOpen_Ioi (convex_Ioi (β / 2)).isPreconnected ?_ ?_
    (Set.mem_Ioi.mpr (by linarith : β / 2 < β)) (hs β hβ) (Set.mem_Ioi.mpr (by linarith : β / 2 < β))
  · intro k b _
    have h1 : HasDerivAt (fun b : ℝ => -(b * E k)) (-(E k)) b := by
      have := (hasDerivAt_id b).mul_const (-(E k))
      simpa using this
    simpa [mul_comm] using h1.exp
  · intro k b hb
    have hb' : β / 2 < b := hb
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (hE k), Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : β / 4 * E k ≤ Real.exp (β / 4 * E k) := by linarith [Real.add_one_le_exp (β / 4 * E k)]
    have h2 : E k ≤ 4 / β * Real.exp (β / 4 * E k) := by
      have : E k = 4 / β * (β / 4 * E k) := by field_simp
      calc E k = 4 / β * (β / 4 * E k) := this
        _ ≤ _ := by gcongr
    have h3 : Real.exp (-(b * E k)) ≤ Real.exp (-(β / 2 * E k)) :=
      Real.exp_le_exp.mpr (by nlinarith [hE k])
    calc E k * Real.exp (-(b * E k)) ≤ (4 / β * Real.exp (β / 4 * E k)) * Real.exp (-(β / 2 * E k)) :=
          mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)
      _ = 4 / β * Real.exp (-(β / 4 * E k)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

section

open Finset Real Filter Topology

open Finset Real Filter Topology

/-- G1. No gap or a negative spacing: the sum over occupations diverges (general `x ≤ 0`). -/
theorem partition_diverges_of_nonpos (x : ℝ) (hx : x ≤ 0) :
    ¬ Summable fun n : ℕ => Real.exp (-(x * n)) := by
  intro h
  have h0 := h.tendsto_atTop_zero
  have h1 : ∀ n : ℕ, (1 : ℝ) ≤ Real.exp (-(x * n)) := fun n => by
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have := ge_of_tendsto' h0 h1
  linarith

/-- G3. Infinitely many modes: if the one-particle weights `r a = e^{-β e_a}` are summable and
bounded by `c < 1` (a positive lowest energy), the product of the one-mode partition functions
converges. -/
theorem infinite_modes_multipliable {ι : Type*} (r : ι → ℝ) (c : ℝ) (hc : c < 1)
    (h0 : ∀ a, 0 ≤ r a) (h1 : ∀ a, r a ≤ c) (hs : Summable r) :
    Multipliable fun a => (1 - r a)⁻¹ := by
  have e : (fun a => (1 - r a)⁻¹) = fun a => 1 + r a / (1 - r a) := by
    funext a
    have : (1 - r a) ≠ 0 := by have := h1 a; intro h; linarith
    field_simp; ring
  rw [e]
  apply Real.multipliable_one_add_of_summable
  have hb : Summable fun a => r a * (1 - c)⁻¹ := hs.mul_right _
  refine Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) hb
  · exact div_nonneg (h0 a) (by have := h1 a; linarith)
  · rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (h0 a)
    apply inv_anti₀ (by linarith) (by have := h1 a; linarith)

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

section

open Real

theorem free_mode_partition (x : ℝ) (hx : 0 < x) :
    ∑' n : ℕ, Real.exp (-(x * n)) = (1 - Real.exp (-x))⁻¹ := by
  have hr : Real.exp (-x) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have e : (fun n : ℕ => Real.exp (-(x * n))) = fun n : ℕ => Real.exp (-x) ^ n := by
    funext n; rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [e, tsum_geometric_of_lt_one (Real.exp_pos _).le hr]

theorem free_mode_summable (x : ℝ) (hx : 0 < x) : Summable fun n : ℕ => Real.exp (-(x * n)) := by
  have hr : Real.exp (-x) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have e : (fun n : ℕ => Real.exp (-(x * n))) = fun n : ℕ => Real.exp (-x) ^ n := by
    funext n; rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [e]; exact summable_geometric_of_lt_one (Real.exp_pos _).le hr

theorem free_mode_mean_occupation (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => Real.log ((1 - Real.exp (-y))⁻¹)) (-(1 / (Real.exp x - 1))) x := by
  have hpos : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    linarith
  have h1 : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) (Real.exp (-x)) x := by
    have := ((hasDerivAt_neg x).exp).const_sub 1
    simpa using this
  have h2 := (h1.log hpos.ne').neg
  have ef : (fun y : ℝ => Real.log ((1 - Real.exp (-y))⁻¹)) = fun y : ℝ => -Real.log (1 - Real.exp (-y)) := by
    funext y; rw [Real.log_inv]
  rw [ef]
  convert h2 using 1
  have hex : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hE : 0 < Real.exp x := Real.exp_pos x
  have hE1 : Real.exp x - 1 ≠ 0 := by
    have : 1 < Real.exp x := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hx
    linarith
  rw [hex]
  field_simp

theorem two_mode_partition_summable (ε₁ ε₂ g β : ℝ) (h1 : 0 < ε₁) (h2 : 0 < ε₂) (hg : 0 ≤ g) (hβ : 0 < β) :
    Summable fun p : ℕ × ℕ => Real.exp (-(β * (ε₁ * p.1 + ε₂ * p.2 + g * p.1 * p.2))) := by
  have hf := free_mode_summable (β * ε₁) (mul_pos hβ h1)
  have hg' := free_mode_summable (β * ε₂) (mul_pos hβ h2)
  have hprod : Summable fun p : ℕ × ℕ => Real.exp (-(β * ε₁ * p.1)) * Real.exp (-(β * ε₂ * p.2)) :=
    hf.mul_of_nonneg hg' (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun p => ?_) hprod
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have : 0 ≤ β * (g * p.1 * p.2) := by positivity
  nlinarith

theorem two_mode_partition_le_free (ε₁ ε₂ g β : ℝ) (h1 : 0 < ε₁) (h2 : 0 < ε₂) (hg : 0 ≤ g) (hβ : 0 < β) :
    ∑' p : ℕ × ℕ, Real.exp (-(β * (ε₁ * p.1 + ε₂ * p.2 + g * p.1 * p.2)))
      ≤ ∑' p : ℕ × ℕ, Real.exp (-(β * ε₁ * p.1)) * Real.exp (-(β * ε₂ * p.2)) := by
  have hf := free_mode_summable (β * ε₁) (mul_pos hβ h1)
  have hg' := free_mode_summable (β * ε₂) (mul_pos hβ h2)
  have hprod : Summable fun p : ℕ × ℕ => Real.exp (-(β * ε₁ * p.1)) * Real.exp (-(β * ε₂ * p.2)) :=
    hf.mul_of_nonneg hg' (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  refine (two_mode_partition_summable ε₁ ε₂ g β h1 h2 hg hβ).tsum_le_tsum (fun p => ?_) hprod
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have : 0 ≤ β * (g * p.1 * p.2) := by positivity
  nlinarith

theorem partition_diverges_without_gap : ¬ Summable fun n : ℕ => Real.exp (-((0 : ℝ) * n)) := by
  simp only [zero_mul, neg_zero, Real.exp_zero]
  intro h
  have := h.tendsto_atTop_zero
  simp at this

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

section

open Finset Real Filter Topology

/-- the mean occupation as a mean -/
theorem mean_occupation (x : ℝ) (hx : 0 < x) :
    (∑' n : ℕ, (n : ℝ) * Real.exp (-(x * n))) / (∑' n : ℕ, Real.exp (-(x * n))) = 1 / (Real.exp x - 1) := by
  have hr : Real.exp (-x) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  have e : ∀ n : ℕ, Real.exp (-(x * n)) = Real.exp (-x) ^ n := by
    intro n; rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.free_mode_partition x hx]
  simp only [e]
  rw [tsum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_of_nonneg (Real.exp_pos _).le])]
  have h1 : 1 - Real.exp (-x) ≠ 0 := by linarith
  have h2 : Real.exp x - 1 ≠ 0 := by
    have : 1 < Real.exp x := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr hx
    linarith
  have h3 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  field_simp
  linear_combination h3

theorem two_mode_partition_hasDerivAt (e₁ e₂ g β : ℝ) (h1 : 0 < e₁) (h2 : 0 < e₂) (hg : 0 ≤ g) (hβ : 0 < β) :
    HasDerivAt (fun b : ℝ => ∑' p : ℕ × ℕ, Real.exp (-(b * (e₁ * p.1 + e₂ * p.2 + g * p.1 * p.2))))
      (∑' p : ℕ × ℕ, -(e₁ * p.1 + e₂ * p.2 + g * p.1 * p.2) *
        Real.exp (-(β * (e₁ * p.1 + e₂ * p.2 + g * p.1 * p.2)))) β :=
  hasDerivAt_partition (fun p : ℕ × ℕ => e₁ * p.1 + e₂ * p.2 + g * p.1 * p.2) (fun p => by positivity)
    (fun b hb => AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics.two_mode_partition_summable e₁ e₂ g b h1 h2 hg hb) β hβ

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

namespace AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics

section

open Finset Real Filter Topology

open Finset Real Filter Topology

/-- G2. The closed form of the uncoupled two-mode partition function (the right side of
`two_mode_partition_le_free`). -/
theorem two_mode_free_closed (ε₁ ε₂ β : ℝ) (h1 : 0 < ε₁) (h2 : 0 < ε₂) (hβ : 0 < β) :
    ∑' p : ℕ × ℕ, Real.exp (-(β * ε₁ * p.1)) * Real.exp (-(β * ε₂ * p.2))
      = (1 - Real.exp (-(β * ε₁)))⁻¹ * (1 - Real.exp (-(β * ε₂)))⁻¹ := by
  have hf := free_mode_summable (β * ε₁) (mul_pos hβ h1)
  have hg := free_mode_summable (β * ε₂) (mul_pos hβ h2)
  rw [← free_mode_partition (β * ε₁) (mul_pos hβ h1), ← free_mode_partition (β * ε₂) (mul_pos hβ h2)]
  rw [tsum_mul_tsum_of_summable_norm hf.norm hg.norm]

/-- G2'. Statement 1 of P03 in its closed form. -/
theorem two_mode_partition_le_closed (ε₁ ε₂ g β : ℝ) (h1 : 0 < ε₁) (h2 : 0 < ε₂) (hg : 0 ≤ g) (hβ : 0 < β) :
    ∑' p : ℕ × ℕ, Real.exp (-(β * (ε₁ * p.1 + ε₂ * p.2 + g * p.1 * p.2)))
      ≤ (1 - Real.exp (-(β * ε₁)))⁻¹ * (1 - Real.exp (-(β * ε₂)))⁻¹ := by
  rw [← two_mode_free_closed ε₁ ε₂ β h1 h2 hβ]
  exact two_mode_partition_le_free ε₁ ε₂ g β h1 h2 hg hβ

end

end AbstractPhysics.QuantumPhysics.QuantumStatisticalMechanics
