import Mathlib.Tactic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Spectral gap

Node of the theory: `QuantumPhysics.GaugeTheory`.
-/

namespace AbstractPhysics.QuantumPhysics.GaugeTheory

section

theorem shift_leaves_gap (H E₀ C : ℝ) : (H + C) - (E₀ + C) = H - E₀ := by ring

theorem two_level_mean_variance (p E : ℝ) :
    (1 - p) * (0 - p * E) ^ 2 + p * (E - p * E) ^ 2 = p * (1 - p) * E ^ 2 := by ring

theorem finite_levels_min_spacing (s : Finset ℝ) (h : 2 ≤ s.card) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → δ ≤ |a - b| := by
  classical
  let t : Finset ℝ := (s.offDiag).image (fun q => |q.1 - q.2|)
  have hne : t.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
    exact ⟨|a - b|, Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩⟩
  refine ⟨t.min' hne, ?_, ?_⟩
  · obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp (Finset.min'_mem t hne)
    rw [← hqe]
    have := (Finset.mem_offDiag.mp hq).2.2
    exact abs_pos.mpr (sub_ne_zero.mpr this)
  · intro a ha b hb hab
    exact Finset.min'_le t _ (Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩)

theorem finite_gaps_no_uniform_bound :
    (∀ n : ℕ, 0 < n → (0 : ℝ) < 1 / n) ∧ ¬ ∃ Δ : ℝ, 0 < Δ ∧ ∀ n : ℕ, 0 < n → Δ ≤ 1 / n := by
  constructor
  · intro n hn; positivity
  · rintro ⟨Δ, hΔ, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / Δ)
    have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
    have h1 := h n (by exact_mod_cast hn0)
    have : 1 / (n : ℝ) < Δ := by
      rw [div_lt_iff₀ hn0]
      have := (div_lt_iff₀ hΔ).mp hn
      linarith
    linarith

theorem scaled_levels_infimum_zero (E r : ℝ) (_hE : 0 < E) (hr0 : 0 < r) (hr1 : r < 1) (ε : ℝ)
    (hε : 0 < ε) : ∃ n : ℕ, r ^ n * E < ε := by
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
  have h2 : Filter.Tendsto (fun n : ℕ => r ^ n * E) Filter.atTop (nhds (0 * E)) := hlim.mul_const E
  rw [zero_mul] at h2
  have := (h2.eventually (gt_mem_nhds hε)).exists
  exact this

/-- The masses `0` and `1/n`: two of them differ, and no positive number is below all the
nonzero ones. -/
theorem M4_without_lower_bound :
    ((0 : ℝ) ≠ 1 / 1) ∧ ¬ ∃ μ : ℝ, 0 < μ ∧ ∀ n : ℕ, 0 < n → μ ≤ 1 / n :=
  ⟨by norm_num, finite_gaps_no_uniform_bound.2⟩

/-- §6.1: with `x = e^{-t}` and `I = ∫₀¹ e^{-Et} dE`, both in `[0, 1]`, the two correlators
differ by at most `η`. -/
theorem correlators_within_tolerance (η x I : ℝ) (hη : 0 ≤ η) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hI0 : 0 ≤ I) (hI1 : I ≤ 1) : |((1 - η) * x + η * I) - x| ≤ η := by
  have : ((1 - η) * x + η * I) - x = η * (I - x) := by ring
  rw [this, abs_mul, abs_of_nonneg hη]
  have : |I - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  nlinarith [abs_nonneg (I - x)]

end

end AbstractPhysics.QuantumPhysics.GaugeTheory
