import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Collinear dynamics

Node of the theory: `SpacetimePhysics.Kinematics`.
-/

namespace AbstractPhysics.SpacetimePhysics.Kinematics

section

/-- **SR (16)–(17):** `|c tanh η| < c` for `c > 0`. -/
theorem speed_bound (c η : ℝ) (hc : 0 < c) : |c * Real.tanh η| < c := by
  have h1 : |Real.tanh η| < 1 := by
    rw [abs_lt]; exact ⟨Real.neg_one_lt_tanh η, Real.tanh_lt_one η⟩
  rw [abs_mul, abs_of_pos hc]; nlinarith [abs_nonneg (Real.tanh η)]

/-- **SR (18):** `1 − v²/c² = 1/cosh²η` for `v = c tanh η`. -/
theorem factor_from_velocity (c η : ℝ) (hc : c ≠ 0) :
    1 - (c * Real.tanh η) ^ 2 / c ^ 2 = 1 / Real.cosh η ^ 2 := by
  have hch : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
  have h := Real.cosh_sq η
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp; linarith

/-- **SR (18)–(19):** `cosh η = 1/√(1 − v²/c²)`. -/
theorem cosh_from_velocity (c η : ℝ) (hc : c ≠ 0) :
    Real.cosh η = 1 / Real.sqrt (1 - (c * Real.tanh η) ^ 2 / c ^ 2) := by
  have hch : 0 < Real.cosh η := Real.cosh_pos η
  rw [factor_from_velocity c η hc, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hch.le]
  field_simp

/-- **SR (21)–(22):** SR (12)–(13) written with `Γ = cosh η`, `v = c tanh η`. -/
theorem transformation_with_velocity (c η t₀ x₀ : ℝ) (hc : c ≠ 0) :
    t₀ * Real.cosh η + x₀ / c * Real.sinh η
        = Real.cosh η * (t₀ + (c * Real.tanh η) * x₀ / c ^ 2)
      ∧ x₀ * Real.cosh η + c * t₀ * Real.sinh η
        = Real.cosh η * (x₀ + (c * Real.tanh η) * t₀) := by
  have hch : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  constructor <;> field_simp

/-- **SR (23)–(24):** the inverse: `t₀ = Γ(t − v x/c²)`, `x₀ = Γ(x − v t)`. -/
theorem inverse_transformation (c η t₀ x₀ : ℝ) (hc : c ≠ 0) :
    Real.cosh η * ((t₀ * Real.cosh η + x₀ / c * Real.sinh η)
        - (c * Real.tanh η) * (x₀ * Real.cosh η + c * t₀ * Real.sinh η) / c ^ 2) = t₀
      ∧ Real.cosh η * ((x₀ * Real.cosh η + c * t₀ * Real.sinh η)
        - (c * Real.tanh η) * (t₀ * Real.cosh η + x₀ / c * Real.sinh η)) = x₀ := by
  have hch : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
  have h := Real.cosh_sq η
  rw [Real.tanh_eq_sinh_div_cosh]
  constructor
  · field_simp; linear_combination (t₀ * c) * h
  · field_simp; linear_combination x₀ * h

/-- **SR §8.1, length contraction:** at equal comparison time (`Δt = 0`),
`Δx₀ = Γ Δx` (SR (24) with `Δt = 0`) gives `L = L₀/Γ`. -/
theorem length_contraction (v η Δx Δx₀ : ℝ) (h : Δx₀ = Real.cosh η * (Δx - v * 0)) :
    Δx = Δx₀ / Real.cosh η := by
  have hch : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
  rw [h]; field_simp; ring

/-- **SR (25)–(26):** the action `S = −E₀(t cosh η − (x/c) sinh η)` is
`−(E₀ cosh η) t + ((E₀/c) sinh η) x`: its coefficients are `−E` and `p`. -/
theorem action_coefficients (E₀ c η t x : ℝ) :
    -E₀ * (t * Real.cosh η - x / c * Real.sinh η)
      = -(E₀ * Real.cosh η) * t + (E₀ / c * Real.sinh η) * x := by ring

/-- **SR (27):** `E² = E₀² + p²c²`. -/
theorem energy_momentum (E₀ c η : ℝ) (hc : c ≠ 0) :
    (E₀ * Real.cosh η) ^ 2 = E₀ ^ 2 + (E₀ / c * Real.sinh η) ^ 2 * c ^ 2 := by
  have h := Real.cosh_sq η
  field_simp; linear_combination (E₀ ^ 2) * h

/-- **SR (28):** `p = E v/c²`. -/
theorem momentum_velocity (E₀ c η : ℝ) (hc : c ≠ 0) :
    E₀ / c * Real.sinh η = (E₀ * Real.cosh η) / c ^ 2 * (c * Real.tanh η) := by
  have hch : Real.cosh η ≠ 0 := (Real.cosh_pos η).ne'
  rw [Real.tanh_eq_sinh_div_cosh]; field_simp

/-- **SR (29)–(30):** with `E₀ = m c²`: `E² = m²c⁴ + p²c²`. -/
theorem energy_momentum_mass (m c η : ℝ) (hc : c ≠ 0) :
    (m * c ^ 2 * Real.cosh η) ^ 2 = m ^ 2 * c ^ 4 + (m * c ^ 2 / c * Real.sinh η) ^ 2 * c ^ 2 := by
  have h := energy_momentum (m * c ^ 2) c η hc
  rw [h]; ring

/-- **SR §9.4:** `dE/dp = p c²/E` on the positive branch `E = √(E₀² + p²c²)`, `E₀ ≠ 0`. -/
theorem energy_deriv (E₀ c p : ℝ) (hE : E₀ ≠ 0) :
    HasDerivAt (fun x => Real.sqrt (E₀ ^ 2 + x ^ 2 * c ^ 2))
      (p * c ^ 2 / Real.sqrt (E₀ ^ 2 + p ^ 2 * c ^ 2)) p := by
  have hpos : 0 < E₀ ^ 2 + p ^ 2 * c ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => E₀ ^ 2 + x ^ 2 * c ^ 2) (2 * p * c ^ 2) p := by
    have h := ((hasDerivAt_pow 2 p).mul_const (c ^ 2)).const_add (E₀ ^ 2)
    convert h using 1; norm_num
  have h2 := h1.sqrt hpos.ne'
  convert h2 using 1
  field_simp

/-- **SR §9.4, low-energy limit:** `E − E₀ = m c² (cosh η − 1)` and
`½ m v² = ½ m c² tanh²η` satisfy `½ m v² ≤ E − E₀`, for `m ≥ 0`. -/
theorem kinetic_lower (m c η : ℝ) (hm : 0 ≤ m) :
    m * (c * Real.tanh η) ^ 2 / 2 ≤ m * c ^ 2 * (Real.cosh η - 1) := by
  have hch : 1 ≤ Real.cosh η := Real.one_le_cosh η
  have h := Real.cosh_sq η
  have ht : Real.tanh η ^ 2 = (Real.cosh η ^ 2 - 1) / Real.cosh η ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, div_pow]; congr 1; linarith
  have key : Real.tanh η ^ 2 / 2 ≤ Real.cosh η - 1 := by
    rw [ht, div_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hch) (sub_nonneg.mpr hch),
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hch) (sub_nonneg.mpr hch)) (by linarith : (0:ℝ) ≤ Real.cosh η)]
  have : m * (c * Real.tanh η) ^ 2 / 2 = m * c ^ 2 * (Real.tanh η ^ 2 / 2) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- **SR §10.1:** `c tanh(η₁ + η₂) = (v₁ + v₂)/(1 + v₁v₂/c²)` for `v_i = c tanh η_i`. -/
theorem velocity_composition (c η₁ η₂ : ℝ) (hc : c ≠ 0) :
    c * Real.tanh (η₁ + η₂)
      = (c * Real.tanh η₁ + c * Real.tanh η₂)
        / (1 + (c * Real.tanh η₁) * (c * Real.tanh η₂) / c ^ 2) := by
  have h1 : Real.cosh η₁ ≠ 0 := (Real.cosh_pos η₁).ne'
  have h2 : Real.cosh η₂ ≠ 0 := (Real.cosh_pos η₂).ne'
  have h12 : Real.cosh (η₁ + η₂) ≠ 0 := (Real.cosh_pos _).ne'
  have hd : Real.cosh η₁ * Real.cosh η₂ + Real.sinh η₁ * Real.sinh η₂ ≠ 0 := by
    rw [← Real.cosh_add]; exact h12
  simp only [Real.tanh_eq_sinh_div_cosh, Real.sinh_add, Real.cosh_add]
  field_simp

/-- **SR §10.2:** for `dt₀ > 0` and `|dx₀| ≤ c dt₀`: `dt = cosh η · dt₀ + (sinh η/c) dx₀ > 0`. -/
theorem time_direction_kept (c η dt₀ dx₀ : ℝ) (hc : 0 < c) (ht : 0 < dt₀)
    (hx : |dx₀| ≤ c * dt₀) : 0 < dt₀ * Real.cosh η + dx₀ / c * Real.sinh η := by
  have h1 : |Real.sinh η| < Real.cosh η := by
    rw [abs_lt]; constructor
    · have := Real.cosh_add_sinh η; linarith [Real.exp_pos η]
    · exact Real.sinh_lt_cosh η
  have h2 : |dx₀ / c * Real.sinh η| ≤ dt₀ * |Real.sinh η| := by
    rw [abs_mul, abs_div, abs_of_pos hc]
    have : |dx₀| / c ≤ dt₀ := by rw [div_le_iff₀ hc]; linarith
    exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
  have h3 : -(dt₀ * |Real.sinh η|) ≤ dx₀ / c * Real.sinh η := by
    have := neg_abs_le (dx₀ / c * Real.sinh η); linarith
  nlinarith [mul_pos ht (sub_pos.mpr h1)]

end

end AbstractPhysics.SpacetimePhysics.Kinematics
