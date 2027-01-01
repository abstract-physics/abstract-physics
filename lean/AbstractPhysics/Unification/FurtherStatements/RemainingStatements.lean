import Mathlib
import AbstractPhysics.AbstractStructure.Statistics.LevelMoments
import AbstractPhysics.AbstractStructure.Statistics.FiniteEntropy

/-!
# Further statements: parts of the statements proved by hand

Node of the theory: `Unification`. Each declaration states a part of a statement of the four
papers whose proof in the text is by hand; the part is named in the row of the statement.

* Paper I: I.13.P01, I.14.X02, I.14.X03, I.09.C02.
* Paper II: II.07.X01, II.08.C07, II.10.C10.
* Paper III: III.02.T03, III.05.T06, III.08.C03, III.08.P01, III.08.X01.
* Paper IV: IV.03.C01, IV.03.T06, IV.05.T03.

Tests on concrete instances: `PhaseOneTest.RemainingStatements`.
-/

open MeasureTheory Finset Matrix
open AbstractPhysics.AbstractStructure.Statistics

namespace AbstractPhysics.Unification.FurtherStatements

/-- I.13.P01 / III.08.P01, part: a multiplication with null level sets has no eigenfunction. -/
theorem multiplication_no_eigenfunction_of_null_levels {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (m : α → ℝ) (f : α → ℂ) (c : ℂ) (hm : ∀ t : ℝ, μ {x | m x = t} = 0)
    (h : ∀ᵐ x ∂μ, (m x : ℂ) * f x = c * f x) : ∀ᵐ x ∂μ, f x = 0 := by
  have hc : ∀ᵐ x ∂μ, m x ≠ c.re := by
    rw [ae_iff]; simpa using hm c.re
  filter_upwards [h, hc] with x hx hxc
  have h2 : ((m x : ℂ) - c) * f x = 0 := by rw [sub_mul, hx, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (by rw [← sub_eq_zero.mp h3]; simp) hxc
  · exact h3

/-- I.14.X02, part: a function carried by the positive half line is an eigenfunction of the
multiplication by `min x 0` for the value zero. -/
theorem min_zero_eigenfunction (ψ : ℝ → ℂ) (hψ : ∀ x, x ≤ 0 → ψ x = 0) (x : ℝ) :
    ((min x 0 : ℝ) : ℂ) * ψ x = 0 := by
  rcases le_or_gt x 0 with h | h
  · rw [hψ x h, mul_zero]
  · rw [min_eq_right h.le]; simp

/-- I.14.X02, part: an eigenfunction for the value zero vanishes almost everywhere on the
negative half line; and no value other than zero has an eigenfunction. -/
theorem min_zero_eigen_support (ψ : ℝ → ℂ) (h : ∀ᵐ x : ℝ, ((min x 0 : ℝ) : ℂ) * ψ x = 0) :
    ∀ᵐ x : ℝ, x < 0 → ψ x = 0 := by
  filter_upwards [h] with x hx hneg
  rw [min_eq_left hneg.le] at hx
  rcases mul_eq_zero.mp hx with h3 | h3
  · exact absurd (by exact_mod_cast h3) hneg.ne
  · exact h3

theorem min_zero_no_other_value (ψ : ℝ → ℂ) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ᵐ x : ℝ, ((min x 0 : ℝ) : ℂ) * ψ x = c * ψ x) : ∀ᵐ x : ℝ, ψ x = 0 := by
  have hc' : ∀ᵐ x : ℝ, x ≠ c.re := by simp [ae_iff]
  filter_upwards [h, hc'] with x hx hxc
  have h2 : (((min x 0 : ℝ) : ℂ) - c) * ψ x = 0 := by rw [sub_mul, hx, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rcases le_or_gt x 0 with hx0 | hx0
    · rw [min_eq_left hx0] at h3
      exact absurd (by rw [← sub_eq_zero.mp h3]; simp) hxc
    · rw [min_eq_right hx0.le] at h3
      exact absurd (by simpa using (sub_eq_zero.mp h3).symm) hc
  · exact h3

/-- II.07.X01, part: the radial integral and the value of the energy. -/
theorem gaussian_charge_energy (γ q ρs w : ℝ) (hw : 0 < w) :
    γ ^ 2 * q ^ 2 / (4 * Real.pi ^ 2 * ρs) * ∫ k in Set.Ioi (0 : ℝ), Real.exp (-(w ^ 2) * k ^ 2)
      = γ ^ 2 * q ^ 2 / (8 * (Real.pi * Real.sqrt Real.pi) * ρs * w) := by
  rw [integral_gaussian_Ioi, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hw.le]
  have hπ : 0 < Real.pi := Real.pi_pos
  have hs : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hπ.le
  have hs0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hπ
  by_cases hρ : ρs = 0
  · subst hρ; simp
  have hs2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hπ.le
  field_simp
  linear_combination (γ ^ 2 * q ^ 2 * 8) * hs2

theorem gaussian_charge_energy_unbounded (C : ℝ) (hC : 0 < C) :
    Filter.Tendsto (fun w : ℝ => C / w) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hC

/-- II.08.C07, part: the two moment equations and the late rate. -/
theorem reversal_moments (k s ν t : ℝ) (hν : ν ≠ 0) :
    HasDerivAt (fun t => k * s / (2 * ν) * (1 - Real.exp (-(2 * ν) * t)))
      (k * s - 2 * ν * (k * s / (2 * ν) * (1 - Real.exp (-(2 * ν) * t)))) t ∧
    HasDerivAt (fun t => (k * s ^ 2 + k ^ 2 * s ^ 2 / ν) * t
        - k ^ 2 * s ^ 2 / (2 * ν ^ 2) * (1 - Real.exp (-(2 * ν) * t)))
      (k * s ^ 2 + 2 * k * s * (k * s / (2 * ν) * (1 - Real.exp (-(2 * ν) * t)))) t := by
  have he : HasDerivAt (fun t : ℝ => Real.exp (-(2 * ν) * t))
      (Real.exp (-(2 * ν) * t) * (-(2 * ν))) t := by
    have := ((hasDerivAt_id t).const_mul (-(2 * ν))).exp
    simpa using this
  constructor
  · have := (he.const_sub 1).const_mul (k * s / (2 * ν))
    convert this using 1
    field_simp; ring
  · have h1 := (hasDerivAt_id t).const_mul (k * s ^ 2 + k ^ 2 * s ^ 2 / ν)
    have h2 := (he.const_sub 1).const_mul (k ^ 2 * s ^ 2 / (2 * ν ^ 2))
    have := h1.sub h2
    convert this using 1
    · funext y; simp [Pi.sub_apply]
    · field_simp; ring

theorem reversal_late_rate (k s ν : ℝ) (hν : 0 < ν) :
    Filter.Tendsto (fun t : ℝ => (k * s ^ 2 + 2 * k * s * (k * s / (2 * ν)
        * (1 - Real.exp (-(2 * ν) * t)))) / 2) Filter.atTop
      (nhds (k * s ^ 2 / 2 + k ^ 2 * s ^ 2 / (2 * ν))) := by
  have h : Filter.Tendsto (fun t : ℝ => Real.exp (-(2 * ν) * t)) Filter.atTop (nhds 0) := by
    apply Real.tendsto_exp_atBot.comp
    exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) Filter.tendsto_id
  have h2 := (((h.const_sub 1).const_mul (k * s / (2 * ν))).const_mul (2 * k * s)).const_add
    (k * s ^ 2) |>.div_const 2
  convert h2 using 2
  field_simp; ring

/-- II.08.C07, part: the action of the two transitions on the readings `x²` and `xσ`. -/
theorem reversal_generator (k ν s x σ : ℝ) (hσ : σ ^ 2 = 1) :
    k * ((x + s * σ) ^ 2 - x ^ 2) + ν * (x ^ 2 - x ^ 2) = k * s ^ 2 + 2 * k * s * (x * σ) ∧
    k * ((x + s * σ) * σ - x * σ) + ν * (x * (-σ) - x * σ) = k * s - 2 * ν * (x * σ) := by
  constructor
  · linear_combination (k * s ^ 2) * hσ
  · linear_combination (k * s) * hσ

/-- III.08.X01, part: the relation of free bosonic modes. -/
theorem free_occupation_log (x : ℝ) (hx : 0 < x) :
    Real.log (1 + 1 / (1 / (Real.exp x - 1))) = x := by
  have : 0 < Real.exp x - 1 := by have := Real.add_one_lt_exp hx.ne'; linarith
  rw [one_div_one_div]; simp

/-- III.02.T03, part: linearity at a point. -/
theorem schrodinger_superposition (a b V : ℝ) (α β ψ₁ ψ₂ dt₁ dt₂ lap₁ lap₂ : ℂ)
    (h₁ : Complex.I * a * dt₁ = -b * lap₁ + V * ψ₁)
    (h₂ : Complex.I * a * dt₂ = -b * lap₂ + V * ψ₂) :
    Complex.I * a * (α * dt₁ + β * dt₂)
      = -b * (α * lap₁ + β * lap₂) + V * (α * ψ₁ + β * ψ₂) := by
  linear_combination α * h₁ + β * h₂

/-- IV.05.T03, part: the response of the mean to the background, and the variance of the force. -/
theorem mean_energy_response {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (ε : ι → ℝ) (β N : ℝ) :
    HasDerivAt (fun n => levelMoment s ε 1 (β * n) / levelMoment s ε 0 (β * n))
      (-(levelMoment s ε 2 (β * N) / levelMoment s ε 0 (β * N)
        - (levelMoment s ε 1 (β * N) / levelMoment s ε 0 (β * N)) ^ 2) * β) N := by
  obtain ⟨-, -, h, -, -⟩ := finite_levels_assembled s hs ε (β * N)
  have hlin : HasDerivAt (fun n : ℝ => β * n) β N := by
    simpa using (hasDerivAt_id N).const_mul β
  exact h.comp N hlin

theorem force_variance {ι : Type*} [Fintype ι] (p ε : ι → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ∑ i, p i * ‖(ε i) • v - (∑ j, p j * ε j) • v‖ ^ 2
      = (∑ i, p i * (ε i - ∑ j, p j * ε j) ^ 2) * ‖v‖ ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

/-- IV.03.C01, part: the comparison function. -/
theorem comparison_solution (m L ε t : ℝ) (hm : 0 < m) (hL : 0 < L) :
    HasDerivAt (fun t => ε / L * (Real.cosh (Real.sqrt (L / m) * t) - 1))
      (ε / L * Real.sqrt (L / m) * Real.sinh (Real.sqrt (L / m) * t)) t ∧
    HasDerivAt (fun t => ε / L * Real.sqrt (L / m) * Real.sinh (Real.sqrt (L / m) * t))
      ((L * (ε / L * (Real.cosh (Real.sqrt (L / m) * t) - 1)) + ε) / m) t := by
  have hω : Real.sqrt (L / m) * Real.sqrt (L / m) = L / m := Real.mul_self_sqrt (by positivity)
  have hlin : HasDerivAt (fun t : ℝ => Real.sqrt (L / m) * t) (Real.sqrt (L / m)) t := by
    simpa using (hasDerivAt_id t).const_mul (Real.sqrt (L / m))
  constructor
  · have := (hlin.cosh.sub_const 1).const_mul (ε / L)
    convert this using 1; ring
  · have := hlin.sinh.const_mul (ε / L * Real.sqrt (L / m))
    have e : (L * (ε / L * (Real.cosh (Real.sqrt (L / m) * t) - 1)) + ε) / m
        = ε / L * Real.sqrt (L / m) * (Real.cosh (Real.sqrt (L / m) * t) * Real.sqrt (L / m)) := by
      have : ε / L * Real.sqrt (L / m) * (Real.cosh (Real.sqrt (L / m) * t) * Real.sqrt (L / m))
          = ε / L * (Real.sqrt (L / m) * Real.sqrt (L / m)) * Real.cosh (Real.sqrt (L / m) * t) := by
        ring
      rw [this, hω]; field_simp; ring
    rw [e]; exact this

section Sectors
variable {ι : Type*} [DecidableEq ι]

/-- `(a_i f)(x') = f(i, x')`. -/
def lower (i : ι) {n : ℕ} (f : (Fin (n + 1) → ι) → ℂ) : (Fin n → ι) → ℂ :=
  fun x => f (Fin.cons i x)

/-- `(a_j† g)(x) = ∑_m ε^m δ(j, x_m) g(x without x_m)`. -/
def raise (ε : ℂ) (j : ι) {n : ℕ} (g : (Fin n → ι) → ℂ) : (Fin (n + 1) → ι) → ℂ :=
  fun x => ∑ m : Fin (n + 1), ε ^ (m : ℕ) * (if x m = j then 1 else 0) * g (m.removeNth x)

/-- III.05.T06, the third relation, for every function (no sector is needed). -/
theorem lower_raise (ε : ℂ) (i j : ι) {n : ℕ} (g : (Fin (n + 1) → ι) → ℂ) (x : Fin (n + 1) → ι) :
    lower i (raise ε j g) x - ε * raise ε j (lower i g) x = if i = j then g x else 0 := by
  unfold lower raise
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  have h0 : (0 : Fin (n + 2)).removeNth (Fin.cons i x : Fin (n + 2) → ι) = x := by
    funext l; simp [Fin.removeNth]
  have hs : ∀ m : Fin (n + 1), (m.succ).removeNth (Fin.cons i x : Fin (n + 2) → ι)
      = Fin.cons i (m.removeNth x) := by
    intro m; funext l
    refine Fin.cases ?_ (fun l' => ?_) l <;> simp [Fin.removeNth]
  have key : ∀ m : Fin (n + 1),
      ε ^ ((m.succ : Fin (n + 2)) : ℕ) * (if (Fin.cons i x : Fin (n + 2) → ι) m.succ = j then (1 : ℂ) else 0)
          * g ((m.succ).removeNth (Fin.cons i x : Fin (n + 2) → ι))
        = ε * (ε ^ (m : ℕ) * (if x m = j then 1 else 0) * g (Fin.cons i (m.removeNth x))) := by
    intro m; rw [hs m, Fin.cons_succ, Fin.val_succ, pow_succ]; ring
  simp only [key, h0, Fin.cons_zero, Fin.val_zero, pow_zero, one_mul]
  by_cases h : i = j <;> simp [h]

/-- III.05.T06, the first relation on a sector. -/
theorem lower_lower (ε : ℂ) (i j : ι) {n : ℕ} (f : (Fin (n + 2) → ι) → ℂ)
    (hf : ∀ x, f (x ∘ Equiv.swap 0 1) = ε * f x) (x : Fin n → ι) :
    lower i (lower j f) x = ε * lower j (lower i f) x := by
  unfold lower
  rw [← hf]
  congr 1
  funext l
  refine Fin.cases ?_ (fun l' => ?_) l
  · simp [Equiv.swap_apply_left]
  · refine Fin.cases ?_ (fun l'' => ?_) l'
    · have : (Equiv.swap (0 : Fin (n + 2)) 1) (Fin.succ 0) = 0 := by
        simp [Equiv.swap_apply_right]
      simp [this]
    · have : (Equiv.swap (0 : Fin (n + 2)) 1) l''.succ.succ = l''.succ.succ := by
        apply Equiv.swap_apply_of_ne_of_ne <;> simp [Fin.ext_iff]
      simp [this]

end Sectors

/-- III.08.C03, part: the symmetric sector of `n` particles against the `n`-th power. -/
theorem symmetric_sector_le_power {κ : Type*} [Fintype κ] [DecidableEq κ] (w : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (n : ℕ) :
    ∑ s ∈ (Finset.univ : Finset κ).sym n, (s.val.map w).prod ≤ (∑ k, w k) ^ n := by
  rw [Finset.sum_pow]
  refine Finset.sum_le_sum fun s _ => ?_
  have h1 : (1 : ℝ) ≤ (s.val.countPerms : ℝ) := by
    have : 0 < s.val.countPerms := by
      unfold Multiset.countPerms Finsupp.multinomial; exact Nat.multinomial_pos ..
    exact_mod_cast this
  have h2 : 0 ≤ (s.val.map w).prod :=
    Multiset.prod_nonneg (by intro a ha; obtain ⟨k, -, rfl⟩ := Multiset.mem_map.mp ha; exact hw k)
  nlinarith

/-- III.08.C03, part: levels not below the free ones give a sum of weights not above. -/
theorem partition_le_of_levels_ge {κ : Type*} [Fintype κ] (lam lam0 : κ → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (h : ∀ k, lam0 k ≤ lam k) : ∑ k, Real.exp (-β * lam k) ≤ ∑ k, Real.exp (-β * lam0 k) :=
  Finset.sum_le_sum fun k _ => Real.exp_le_exp.mpr (by nlinarith [h k])

/-- I.09.C02, the converse: the cross product is alternating and not zero. -/
theorem cross_alternating_nonzero :
    (∀ u : Fin 3 → ℝ, u ⨯₃ u = 0) ∧ ∃ u v : Fin 3 → ℝ, u ⨯₃ v ≠ 0 := by
  refine ⟨cross_self, ![1, 0, 0], ![0, 1, 0], fun h => ?_⟩
  have := congrFun h 2
  simp [cross_apply] at this

/-- II.10.C10, part: at every parameter not negative the entropy of the Gibbs weights is above
the logarithm of the multiplicity of the lowest level, when a higher level exists. -/
theorem gibbs_entropy_gt_log_ground {ι : Type*} [Fintype ι] [DecidableEq ι] (E : ι → ℝ)
    (β E₀ : ℝ) (hβ : 0 ≤ β) (hmin : ∀ i, E₀ ≤ E i) (h0 : ∃ i, E i = E₀) (hex : ∃ i, E₀ < E i) :
    Real.log ((Finset.univ.filter fun i => E i = E₀).card : ℝ)
      < shannon (fun i => Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)) := by
  classical
  set Z := ∑ j, Real.exp (-β * E j) with hZdef
  have hZ : 0 < Z := Finset.sum_pos (fun j _ => Real.exp_pos _) ⟨h0.choose, Finset.mem_univ _⟩
  have hterm : ∀ i, Real.exp (-β * E i) / Z * (β * E₀ + Real.log Z)
      ≤ Real.negMulLog (Real.exp (-β * E i) / Z) := by
    intro i
    have hp : 0 ≤ Real.exp (-β * E i) / Z := (div_pos (Real.exp_pos _) hZ).le
    have hl : Real.log (Real.exp (-β * E i) / Z) = -β * E i - Real.log Z := by
      rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
    unfold Real.negMulLog
    rw [hl]
    have : β * E₀ ≤ β * E i := mul_le_mul_of_nonneg_left (hmin i) hβ
    nlinarith
  have hsum : ∑ i, Real.exp (-β * E i) / Z = 1 := by
    rw [← Finset.sum_div]; exact div_self hZ.ne'
  have hS : β * E₀ + Real.log Z ≤ shannon (fun i => Real.exp (-β * E i) / Z) := by
    unfold shannon
    calc β * E₀ + Real.log Z
        = ∑ i, Real.exp (-β * E i) / Z * (β * E₀ + Real.log Z) := by
          rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => hterm i
  have hg : ((Finset.univ.filter fun i => E i = E₀).card : ℝ) < Real.exp (β * E₀) * Z := by
    obtain ⟨k, hk⟩ := hex
    have e : Real.exp (β * E₀) * Z = ∑ j, Real.exp (β * (E₀ - E j)) := by
      rw [hZdef, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Real.exp_add]; congr 1; ring
    rw [e, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => E i = E₀)]
    have h1' : ∀ j ∈ Finset.univ.filter (fun i => E i = E₀), Real.exp (β * (E₀ - E j)) = 1 := by
      intro j hj
      rw [(Finset.mem_filter.mp hj).2, sub_self, mul_zero, Real.exp_zero]
    have h1 : ∑ j ∈ Finset.univ.filter (fun i => E i = E₀), Real.exp (β * (E₀ - E j))
        = (Finset.univ.filter fun i => E i = E₀).card := by
      rw [Finset.sum_congr rfl h1', Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : 0 < ∑ j ∈ Finset.univ.filter (fun i => ¬ E i = E₀), Real.exp (β * (E₀ - E j)) :=
      Finset.sum_pos (fun j _ => Real.exp_pos _)
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.ne'⟩⟩
    linarith
  have hgpos : (0 : ℝ) < (Finset.univ.filter fun i => E i = E₀).card := by
    obtain ⟨i, hi⟩ := h0
    exact_mod_cast Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have := Real.log_lt_log hgpos hg
  rw [Real.log_mul (Real.exp_pos _).ne' hZ.ne', Real.log_exp] at this
  linarith

/-- The quadratic invariant of three two-component systems on functions of three labels:
`S² = 3/4 + P₀₁ + P₀₂ + P₁₂` (from `s_a · s_b = P_ab / 2 - 1/4`). -/
noncomputable def quadInv (f : (Fin 3 → Fin 2) → ℂ) : (Fin 3 → Fin 2) → ℂ := fun x =>
  (3 / 4 : ℂ) * f x + f (x ∘ Equiv.swap 0 1) + f (x ∘ Equiv.swap 0 2) + f (x ∘ Equiv.swap 1 2)

theorem quadInv_symmetric (f : (Fin 3 → Fin 2) → ℂ)
    (h : ∀ (σ : Equiv.Perm (Fin 3)) x, f (x ∘ σ) = f x) (x : Fin 3 → Fin 2) :
    quadInv f x = (15 / 4 : ℂ) * f x := by
  unfold quadInv
  rw [h, h, h]; ring

/-- On the functions whose sum over the three exchanges vanishes (the two copies of the
two-dimensional block) the value is `3/4`. -/
theorem quadInv_mixed (f : (Fin 3 → Fin 2) → ℂ)
    (h : ∀ x, f (x ∘ Equiv.swap 0 1) + f (x ∘ Equiv.swap 0 2) + f (x ∘ Equiv.swap 1 2) = 0)
    (x : Fin 3 → Fin 2) : quadInv f x = (3 / 4 : ℂ) * f x := by
  unfold quadInv
  linear_combination h x

/-- A function on the line with value zero at zero and derivative not negative on `[0, ∞)` is
not negative there. -/
theorem nonneg_of_deriv_nonneg (f f' : ℝ → ℝ) (hd : ∀ y, HasDerivAt f (f' y) y) (h0 : f 0 = 0)
    (hf' : ∀ y, 0 ≤ y → 0 ≤ f' y) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun y _ => (hd y).continuousAt.continuousWithinAt
    · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [(hd y).deriv]
      exact hf' y (interior_subset hy)
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  rwa [h0] at this

/-- IV.03.T06, part: with `x = β a ω > 0`, the mean energy with the half quantum, in units of
`1/β`, is `x (1/2 + 1/(eˣ - 1))`; its excess over the classical value `1` is not negative and
at most `x²/12`. -/
theorem oscillator_excess_bounds (x : ℝ) (hx : 0 < x) :
    0 ≤ x * (1 / 2 + 1 / (Real.exp x - 1)) - 1 ∧
      x * (1 / 2 + 1 / (Real.exp x - 1)) - 1 ≤ x ^ 2 / 12 := by
  have hpos : 0 < Real.exp x - 1 := by have := Real.add_one_lt_exp hx.ne'; linarith
  have hexp : ∀ y : ℝ, HasDerivAt (fun y => Real.exp y) (Real.exp y) y := Real.hasDerivAt_exp
  have hid : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y) 1 y := hasDerivAt_id
  -- lower bound
  have low : 0 ≤ (x - 2) * Real.exp x + x + 2 := by
    refine nonneg_of_deriv_nonneg (fun y => (y - 2) * Real.exp y + y + 2)
      (fun y => (y - 1) * Real.exp y + 1) ?_ (by simp) ?_ x hx.le
    · intro y
      have h := ((((hid y).sub_const 2).mul (hexp y)).add (hid y)).add_const 2
      convert h using 1
      ring
    · intro y _
      have h := Real.add_one_le_exp (-y)
      have he : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
      have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos y).le
      rw [he] at h2
      linarith
  -- upper bound, by three steps
  have k2 : ∀ y, 0 ≤ y → 0 ≤ (y ^ 2 - 2 * y + 2) * Real.exp y - 2 := by
    intro y hy
    refine nonneg_of_deriv_nonneg (fun y => (y ^ 2 - 2 * y + 2) * Real.exp y - 2)
      (fun y => y ^ 2 * Real.exp y) ?_ (by simp) ?_ y hy
    · intro z
      have hp : HasDerivAt (fun z : ℝ => z ^ 2 - 2 * z + 2) (2 * z - 2) z := by
        have := (((hid z).pow 2).sub ((hid z).const_mul 2)).add_const 2
        convert this using 1; simp
      have h := (hp.mul (hexp z)).sub_const 2
      convert h using 1
      ring
    · intro z _; positivity
  have k1 : ∀ y, 0 ≤ y → 0 ≤ (y ^ 2 - 4 * y + 6) * Real.exp y - 2 * y - 6 := by
    intro y hy
    refine nonneg_of_deriv_nonneg (fun y => (y ^ 2 - 4 * y + 6) * Real.exp y - 2 * y - 6)
      (fun y => (y ^ 2 - 2 * y + 2) * Real.exp y - 2) ?_ (by norm_num) k2 y hy
    intro z
    have hp : HasDerivAt (fun z : ℝ => z ^ 2 - 4 * z + 6) (2 * z - 4) z := by
      have := (((hid z).pow 2).sub ((hid z).const_mul 4)).add_const 6
      convert this using 1; simp
    have h := ((hp.mul (hexp z)).sub ((hid z).const_mul 2)).sub_const 6
    convert h using 1
    ring
  have k0 : 0 ≤ (x ^ 2 - 6 * x + 12) * Real.exp x - (x ^ 2 + 6 * x + 12) := by
    refine nonneg_of_deriv_nonneg (fun y => (y ^ 2 - 6 * y + 12) * Real.exp y - (y ^ 2 + 6 * y + 12))
      (fun y => (y ^ 2 - 4 * y + 6) * Real.exp y - 2 * y - 6) ?_ (by simp) k1 x hx.le
    intro z
    have hp : HasDerivAt (fun z : ℝ => z ^ 2 - 6 * z + 12) (2 * z - 6) z := by
      have := (((hid z).pow 2).sub ((hid z).const_mul 6)).add_const 12
      convert this using 1; simp
    have hq : HasDerivAt (fun z : ℝ => z ^ 2 + 6 * z + 12) (2 * z + 6) z := by
      have := (((hid z).pow 2).add ((hid z).const_mul 6)).add_const 12
      convert this using 1; simp
    have h := (hp.mul (hexp z)).sub hq
    convert h using 1
    ring
  have e1 : x * (1 / 2 + 1 / (Real.exp x - 1)) - 1
      = ((x - 2) * Real.exp x + x + 2) / (2 * (Real.exp x - 1)) := by
    field_simp; ring
  have e2 : x ^ 2 / 12 - (x * (1 / 2 + 1 / (Real.exp x - 1)) - 1)
      = ((x ^ 2 - 6 * x + 12) * Real.exp x - (x ^ 2 + 6 * x + 12)) / (12 * (Real.exp x - 1)) := by
    field_simp; ring
  refine ⟨by rw [e1]; exact div_nonneg low (by positivity), ?_⟩
  have h3 : 0 ≤ x ^ 2 / 12 - (x * (1 / 2 + 1 / (Real.exp x - 1)) - 1) := by
    rw [e2]; exact div_nonneg k0 (by positivity)
  linarith

end AbstractPhysics.Unification.FurtherStatements
