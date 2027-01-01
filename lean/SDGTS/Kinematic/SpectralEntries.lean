import Mathlib.Tactic

/-!
# SDGT-S: the map of the kinematic branch written in frequency and wave number

The map of the theory's derived kinematic branch (MS (34)–(36)) between a
baseline description and a comparison description, for a process of baseline frequency `ω₀` that
has the frequency `ω` and the wave number `κ = |k|` in the comparison description. No velocity
is used; the entries of the map are `a = ω/ω₀`, `b = κ/ω₀`, `d = (ω² − ω₀²)/(ω₀ κ)`.

* `entry_d` — the fourth entry is forced by the unit determinant.
* `phase_all_increments` — `ω dt − κ dx = ω₀ dt₀` for all increments.
* `contraction` — at a common comparison time lengths along `k` are multiplied by `ω₀/ω`.
* `composite_diag`, `common_ratio` — two maps along one direction compose to a map of the
  family exactly when `(ω² − ω₀²)/κ²` is the same for both: the theory's 06 (24) with its
  constant.
* `every_species` — the same constant for a process with another baseline frequency.
* `along_process` — along the process the phase is `(ω₀²/ω) dt`.
* `relation_kept` — the relation is kept under a further map.
* `turning_perp` — perpendicular directions: products of the two spectral vectors.
* `composite_time` — the composite time factor in frequency ratios.
-/

namespace SDGTS.SpectralEntries

/-- Entries of the map from the temporal law (`a = ω/ω₀`), the time row read as a phase
(`b = κ/ω₀`, `κ = |k|`), and the unit determinant of MS (36): the fourth entry is forced. -/
theorem entry_d (ω ω₀ κ a b d : ℝ) (h0 : ω₀ ≠ 0) (hκ : κ ≠ 0)
    (ha : a = ω / ω₀) (hb : b = κ / ω₀) (hdet : a ^ 2 - b * d = 1) :
    d = (ω ^ 2 - ω₀ ^ 2) / (ω₀ * κ) := by
  subst ha hb
  have h : κ / ω₀ * d = (ω / ω₀) ^ 2 - 1 := by linarith
  field_simp at h ⊢
  linarith

/-- The phase identity for all increments: `ω dt − κ dx = ω₀ dt₀`. -/
theorem phase_all_increments (ω ω₀ κ dt₀ dx₀ : ℝ) (h0 : ω₀ ≠ 0) (hκ : κ ≠ 0) :
    ω * (ω / ω₀ * dt₀ + κ / ω₀ * dx₀)
      - κ * ((ω ^ 2 - ω₀ ^ 2) / (ω₀ * κ) * dt₀ + ω / ω₀ * dx₀) = ω₀ * dt₀ := by
  field_simp; ring

/-- Contraction at a common comparison time, in the spectral entries: factor `ω₀/ω`. -/
theorem contraction (ω ω₀ κ dt₀ dx₀ : ℝ) (h0 : ω₀ ≠ 0) (hκ : κ ≠ 0) (hω : ω ≠ 0)
    (hcommon : ω / ω₀ * dt₀ + κ / ω₀ * dx₀ = 0) :
    (ω ^ 2 - ω₀ ^ 2) / (ω₀ * κ) * dt₀ + ω / ω₀ * dx₀ = ω₀ / ω * dx₀ := by
  have hdt : dt₀ = -(κ * dx₀) / ω := by
    field_simp at hcommon ⊢; linarith
  subst hdt; field_simp; ring

/-- Composition along one direction keeps `a = e` exactly when the two maps have the same
ratio `d/b`. -/
theorem composite_diag (a₁ b₁ d₁ a₂ b₂ d₂ : ℝ) :
    a₂ * a₁ + b₂ * d₁ = d₂ * b₁ + a₂ * a₁ ↔ b₂ * d₁ = d₂ * b₁ := by
  constructor <;> intro h <;> linarith

/-- In spectral entries that condition is: one value of `(ω² − ω₀²)/κ²` for both states. -/
theorem common_ratio (ω₁ ω₂ ω₀ κ₁ κ₂ : ℝ) (h0 : ω₀ ≠ 0) (h1 : κ₁ ≠ 0) (h2 : κ₂ ≠ 0) :
    κ₂ / ω₀ * ((ω₁ ^ 2 - ω₀ ^ 2) / (ω₀ * κ₁)) = (ω₂ ^ 2 - ω₀ ^ 2) / (ω₀ * κ₂) * (κ₁ / ω₀)
      ↔ (ω₁ ^ 2 - ω₀ ^ 2) / κ₁ ^ 2 = (ω₂ ^ 2 - ω₀ ^ 2) / κ₂ ^ 2 := by
  constructor <;> intro h <;> field_simp at h ⊢ <;> linarith

/-- The same constant for every kind of process: a process with another `ω₀'` under the same
map has `(ω'² − ω₀'²) = (d/b) κ'²`. -/
theorem every_species (a b d ω₀' : ℝ) (hb : b ≠ 0) (hdet : a ^ 2 - b * d = 1) :
    (a * ω₀') ^ 2 - ω₀' ^ 2 = d / b * (b * ω₀') ^ 2 := by
  have hb' := hb
  field_simp; linear_combination ω₀' ^ 2 * hdet

/-- Along the process (`dx₀ = 0`): `ω dt − k dx = (ω₀²/ω) dt`, the theory's evolution phase. -/
theorem along_process (a b d ω₀ dt₀ : ℝ) (ha : a ≠ 0) (h0 : ω₀ ≠ 0) (hdet : a ^ 2 - b * d = 1) :
    a * ω₀ * (a * dt₀) - b * ω₀ * (d * dt₀) = ω₀ ^ 2 / (a * ω₀) * (a * dt₀) := by
  have h : ω₀ ^ 2 / (a * ω₀) * (a * dt₀) = ω₀ * dt₀ := by field_simp
  rw [h]; linear_combination ω₀ * dt₀ * hdet

/-- The pair `(ω, k)` under a further map along the same line: the relation is kept. -/
theorem relation_kept (a b c ω κ : ℝ) (hdet : a ^ 2 - b * (c ^ 2 * b) = 1) :
    (a * ω + c ^ 2 * b * κ) ^ 2 - c ^ 2 * (a * κ + b * ω) ^ 2 = ω ^ 2 - c ^ 2 * κ ^ 2 := by
  linear_combination (ω ^ 2 - c ^ 2 * κ ^ 2) * hdet

/-- Perpendicular directions: the two spectral vectors `k' = (s₁, r₁ s₂)`, `−k̃ = (r₂ s₁, s₂)`
(in units `ω₀/c_*`): their cross and dot products. -/
theorem turning_perp (r₁ r₂ s₁ s₂ : ℝ) (h₁ : s₁ ^ 2 = r₁ ^ 2 - 1) (h₂ : s₂ ^ 2 = r₂ ^ 2 - 1) :
    (r₁ * s₂) * (r₂ * s₁) - s₁ * s₂ = s₁ * s₂ * (r₁ * r₂ - 1)
    ∧ s₁ * (r₂ * s₁) + (r₁ * s₂) * s₂ = (r₁ * r₂ - 1) * (r₁ + r₂)
    ∧ s₁ ^ 2 + (r₁ * s₂) ^ 2 = (r₂ * s₁) ^ 2 + s₂ ^ 2 := by
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination r₂ * h₁ + r₁ * h₂
  · linear_combination (1 - r₂ ^ 2) * h₁ + (r₁ ^ 2 - 1) * h₂

/-- Composite time factor in frequency ratios (perpendicular or not: `cosα` given). -/
theorem composite_time (a₁ a₂ d₁ d₂ c s₁ s₂ cosα : ℝ) (hc : c ≠ 0)
    (hd₁ : d₁ = c * s₁) (hd₂ : d₂ = c * s₂) :
    a₁ * a₂ + cosα * d₁ * d₂ / c ^ 2 = a₁ * a₂ + cosα * s₁ * s₂ := by
  subst hd₁ hd₂; field_simp

end SDGTS.SpectralEntries
