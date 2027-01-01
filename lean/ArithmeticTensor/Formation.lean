import Mathlib

/-!
# Formation and temperature of a coherent state

The topical paper on arithmetic tensor geometry, chapter 13.

* `stiffness_bound` — the stiffness is at most `n / m`, whatever the interaction.
* `film_temperature_bound` — the bound for the temperature of a film.
* `composite_temperature` — the temperature of composites of the label `g` where only their inertia,
  their number and the action constant enter.
* `ratio_antitone`, `log_cosh_upper`, `log_cosh_lower` — the function `tanh x / x`.
* `response_strictMono`, `response_le`, `formation_iff`, `temperature_unique`, `temperature_bound` —
  the condition for the formation of order in the collective model.
* `deformation_minimum`, `binding`, `full_place_lowest` — attraction by deformation and the capacity
  of a place.
-/

namespace ArithmeticTensor.Formation

open Real

/-! ## Bounds that do not depend on the interaction -/

/-- `F A` is the least value of energy minus temperature times entropy in the field `A`, attained at
`σ0` for `A = 0`; the field enters the energy of `σ0` by a linear term and by `A² n / 2m`. -/
theorem stiffness_bound {St : Type*} (E : ℝ → St → ℝ) (S : St → ℝ) (T : ℝ) (F : ℝ → ℝ) (σ0 : St)
    (j n m J : ℝ) (hle : ∀ A σ, F A ≤ E A σ - T * S σ) (h0 : F 0 = E 0 σ0 - T * S σ0)
    (hE : ∀ A, E A σ0 = E 0 σ0 + A * j + A ^ 2 * n / (2 * m))
    (hJ : ∀ ε > 0, ∃ A ≠ 0, (J - ε) * A ^ 2 ≤ F A + F (-A) - 2 * F 0) : J ≤ n / m := by
  have key : ∀ A, F A + F (-A) - 2 * F 0 ≤ n / m * A ^ 2 := by
    intro A
    have h1 := hle A σ0
    have h2 := hle (-A) σ0
    rw [hE] at h1 h2
    have h3 : A ^ 2 * n / (2 * m) + A ^ 2 * n / (2 * m) = n / m * A ^ 2 := by
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · field_simp; ring
    have h4 : (-A) ^ 2 = A ^ 2 := by ring
    rw [h4] at h2
    linarith
  by_contra hc
  push Not at hc
  obtain ⟨A, hA, h⟩ := hJ ((J - n / m) / 2) (by linarith)
  have h5 : 0 < A ^ 2 := by positivity
  nlinarith [key A]

/-- With the relation of a film, `T = π J / 2 g²`, and `J ≤ ħ² n / m`. -/
theorem film_temperature_bound {T J hbar n m g : ℝ} (hg : 0 < g)
    (hT : T = π * J / (2 * g ^ 2)) (hJ : J ≤ hbar ^ 2 * n / m) :
    T ≤ (π * hbar ^ 2 * n / m) / (2 * g ^ 2) := by
  rw [hT]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc π * J ≤ π * (hbar ^ 2 * n / m) := by apply mul_le_mul_of_nonneg_left hJ pi_pos.le
    _ = π * hbar ^ 2 * n / m := by ring

/-- A temperature that depends on inertia and density only, with the powers that the units force, goes
as `g ^ -(1 + 2/d)` for composites of `g` parts. -/
theorem composite_temperature {T : ℝ → ℝ → ℝ} {d : ℝ}
    (hm : ∀ a m n, 0 < a → T (a * m) n = a⁻¹ * T m n)
    (hn : ∀ b m n, 0 < b → T m (b * n) = b ^ (2 / d) * T m n) {g m n : ℝ} (hg : 0 < g) :
    T (g * m) (g⁻¹ * n) = g ^ (-(1 + 2 / d)) * T m n := by
  rw [hm g m _ hg, hn g⁻¹ m n (inv_pos.mpr hg), ← mul_assoc]
  congr 1
  rw [inv_rpow hg.le, ← rpow_neg hg.le, ← rpow_neg_one g, ← rpow_add hg]
  congr 1; ring

/-! ## The function `tanh x / x` -/

/-- `tanh x / x`, with the value one at zero. -/
noncomputable def ratio (x : ℝ) : ℝ := if x = 0 then 1 else tanh x / x

theorem tanh_div_antitone : AntitoneOn (fun x : ℝ => tanh x / x) (Set.Ioi 0) := by
  have hd : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun x : ℝ => tanh x / x)
      ((((cosh x * cosh x - sinh x * sinh x) / cosh x ^ 2) * x - tanh x * 1) / x ^ 2) x := by
    intro x hx
    have h1 : HasDerivAt tanh ((cosh x * cosh x - sinh x * sinh x) / cosh x ^ 2) x := by
      have := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      simp [tanh_eq_sinh_div_cosh]
    exact h1.div (hasDerivAt_id x) (ne_of_gt hx)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioi]; exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi]
    intro x hx
    rw [(hd x hx).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have hx0 : (0 : ℝ) < x := hx
    have hc := cosh_pos x
    have h1 : cosh x * cosh x - sinh x * sinh x = 1 := by nlinarith [cosh_sq x]
    have h2 : x ≤ sinh x := self_le_sinh_iff.mpr hx0.le
    have h3 : 1 ≤ cosh x := one_le_cosh x
    rw [h1, tanh_eq_sinh_div_cosh, mul_one, sub_nonpos]
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) hc]
    nlinarith [mul_pos hx0 hc, mul_nonneg (sub_nonneg.mpr h2) hc.le,
      mul_nonneg (mul_nonneg (hx0.le.trans h2) hc.le) (sub_nonneg.mpr h3)]

theorem ratio_le_one (x : ℝ) (hx : 0 ≤ x) : ratio x ≤ 1 := by
  unfold ratio
  split_ifs with h
  · exact le_rfl
  · have hx0 : 0 < x := lt_of_le_of_ne hx (Ne.symm h)
    rw [div_le_one hx0, tanh_eq_sinh_div_cosh, div_le_iff₀ (cosh_pos x)]
    -- sinh x ≤ x cosh x
    have hmono : MonotoneOn (fun x : ℝ => x * cosh x - sinh x) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
      intro y hy
      rw [interior_Ici] at hy
      have : HasDerivAt (fun x : ℝ => x * cosh x - sinh x) (1 * cosh y + y * sinh y - cosh y) y :=
        ((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)
      rw [this.deriv]
      have hy0 : (0 : ℝ) < y := hy
      nlinarith [mul_pos hy0 (sinh_pos_iff.mpr hy0)]
    have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
    simp at this
    linarith

theorem ratio_antitone : AntitoneOn ratio (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with h | h
  · have hx0 : x = 0 := h.symm
    have : ratio x = 1 := by simp [ratio, hx0]
    rw [this]; exact ratio_le_one y hy
  · have hy0 : 0 < y := lt_of_lt_of_le h hxy
    simp only [ratio, h.ne', hy0.ne', ite_false]
    exact tanh_div_antitone h hy0 hxy

theorem tanh_strict {x y : ℝ} (h : x < y) : tanh x < tanh y := by
  have h1 : tanh y - tanh x = sinh (y - x) / (cosh y * cosh x) := by
    have hx := (cosh_pos x).ne'
    have hy := (cosh_pos y).ne'
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_sub]
    field_simp
  have h2 : 0 < sinh (y - x) / (cosh y * cosh x) :=
    div_pos (sinh_pos_iff.mpr (sub_pos.mpr h)) (mul_pos (cosh_pos y) (cosh_pos x))
  linarith

theorem hasDerivAt_tanh' (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have h1 : cosh x * cosh x - sinh x * sinh x = 1 := by nlinarith [cosh_sq x]
  rw [h1] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  simp [tanh_eq_sinh_div_cosh]

theorem ratio_eq_dslope : ratio = dslope tanh 0 := by
  funext x
  unfold ratio
  split_ifs with h
  · rw [h, dslope_same, (hasDerivAt_tanh' 0).deriv]; simp
  · rw [dslope_of_ne _ h, slope_def_field]; simp

theorem ratio_continuous : Continuous ratio := by
  rw [ratio_eq_dslope, continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | h
  · exact continuousAt_dslope_same.mpr (hasDerivAt_tanh' 0).differentiableAt
  · exact (continuousAt_dslope_of_ne h).mpr (hasDerivAt_tanh' x).continuousAt

theorem mul_ratio (x : ℝ) : x * ratio x = tanh x := by
  unfold ratio
  split_ifs with h
  · simp [h]
  · field_simp

theorem hasDerivAt_log_cosh (c x : ℝ) :
    HasDerivAt (fun t => log (cosh t) - c * t ^ 2 / 2) (x * (ratio x - c)) x := by
  have h1 := (hasDerivAt_cosh x).log (cosh_pos x).ne'
  have h2 := (((hasDerivAt_id x).pow 2).const_mul c).div_const 2
  refine (h1.sub h2).congr_deriv ?_
  rw [mul_sub, mul_ratio, tanh_eq_sinh_div_cosh]; simp; ring

/-- `log cosh` as a function of the square of its argument lies below its tangent. -/
theorem log_cosh_upper {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    log (cosh y) - log (cosh x) ≤ (y ^ 2 - x ^ 2) / 2 * ratio x := by
  have h : AntitoneOn (fun t => log (cosh t) - ratio x * t ^ 2 / 2) (Set.Ici x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici x)
    · exact fun t _ => (hasDerivAt_log_cosh _ t).continuousAt.continuousWithinAt
    · exact fun t _ => (hasDerivAt_log_cosh _ t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht' : x < t := ht
      rw [(hasDerivAt_log_cosh _ t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (hx.trans ht'.le)
        (sub_nonpos.mpr (ratio_antitone hx (hx.trans ht'.le) ht'.le))
  have := h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxy) hxy
  simp only at this
  nlinarith

theorem log_cosh_lower {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (y ^ 2 - x ^ 2) / 2 * ratio y ≤ log (cosh y) - log (cosh x) := by
  have h : MonotoneOn (fun t => log (cosh t) - ratio y * t ^ 2 / 2) (Set.Icc x y) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x y)
    · exact fun t _ => (hasDerivAt_log_cosh _ t).continuousAt.continuousWithinAt
    · exact fun t _ => (hasDerivAt_log_cosh _ t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_log_cosh _ t).deriv]
      exact mul_nonneg (hx.trans ht.1.le)
        (sub_nonneg.mpr (ratio_antitone (hx.trans ht.1.le) (hx.trans hxy) ht.2.le))
  have := h (Set.left_mem_Icc.mpr hxy) (Set.right_mem_Icc.mpr hxy) hxy
  simp only at this
  nlinarith

/-! ## The collective model -/

section Collective

variable {K : Type*} (s : Finset K) (c ξ : K → ℝ)

/-- The response of the levels `ξ k ≥ 0` with the weights `c k` at the inverse temperature `β`: the sum
of `c k tanh (β ξ k / 2) / (2 ξ k)`. -/
noncomputable def response (β : ℝ) : ℝ := ∑ k ∈ s, c k * (β / 4 * ratio (β * ξ k / 2))

/-- The free energy with the square `x` of the amplitude of the order, without the part that does not
depend on it. -/
noncomputable def freeEnergy (V β x : ℝ) : ℝ :=
  x / V - ∑ k ∈ s, c k * (2 / β * log (cosh (β * √(ξ k ^ 2 + x) / 2)))

theorem response_term {β ξ : ℝ} (hξ : ξ ≠ 0) (hβ : β ≠ 0) :
    β / 4 * ratio (β * ξ / 2) = tanh (β * ξ / 2) / (2 * ξ) := by
  have h : β * ξ / 2 ≠ 0 := by positivity
  rw [ratio, if_neg h]; field_simp; ring

theorem response_le {β : ℝ} (hβ : 0 ≤ β) (hc : ∀ k ∈ s, 0 ≤ c k) (hξ : ∀ k ∈ s, 0 ≤ ξ k) :
    response s c ξ β ≤ β / 4 * ∑ k ∈ s, c k := by
  rw [response, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have h1 := ratio_le_one (β * ξ k / 2) (by have := hξ k hk; positivity)
  have h2 : 0 ≤ c k * (β / 4) := mul_nonneg (hc k hk) (by positivity)
  nlinarith

theorem response_strictMono (hc : ∀ k ∈ s, 0 ≤ c k) (hξ : ∀ k ∈ s, 0 ≤ ξ k)
    (hpos : ∃ k ∈ s, 0 < c k) : StrictMonoOn (response s c ξ) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0 : ℝ) < a := ha
  have hb' : (0 : ℝ) < b := hb
  have term : ∀ k ∈ s, a / 4 * ratio (a * ξ k / 2) < b / 4 * ratio (b * ξ k / 2) := by
    intro k hk
    rcases eq_or_lt_of_le (hξ k hk) with h | h
    · rw [← h]; simp [ratio]; linarith
    · rw [response_term h.ne' ha'.ne', response_term h.ne' hb'.ne']
      apply div_lt_div_of_pos_right _ (by positivity)
      apply tanh_strict; nlinarith
  obtain ⟨j, hj, hcj⟩ := hpos
  exact Finset.sum_lt_sum (fun k hk => mul_le_mul_of_nonneg_left (term k hk).le (hc k hk))
    ⟨j, hj, mul_lt_mul_of_pos_left (term j hj) hcj⟩

/-- **The condition for formation.** Some state with order has a lower free energy than the state
without order exactly when the interaction times the response is larger than one. -/
theorem formation_iff {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) (hc : ∀ k ∈ s, 0 ≤ c k)
    (hξ : ∀ k ∈ s, 0 ≤ ξ k) :
    (∃ x > 0, freeEnergy s c ξ V β x < freeEnergy s c ξ V β 0) ↔ 1 < V * response s c ξ β := by
  have hroot : ∀ k ∈ s, √(ξ k ^ 2 + 0) = ξ k := fun k hk => by rw [add_zero, sqrt_sq (hξ k hk)]
  have harg : ∀ k ∈ s, ∀ x, 0 ≤ x → 0 ≤ β * ξ k / 2 ∧ β * ξ k / 2 ≤ β * √(ξ k ^ 2 + x) / 2 ∧
      ((β * √(ξ k ^ 2 + x) / 2) ^ 2 - (β * ξ k / 2) ^ 2) / 2 = β ^ 2 * x / 8 := by
    intro k hk x hx
    have h0 := hξ k hk
    refine ⟨by positivity, ?_, ?_⟩
    · have : ξ k ≤ √(ξ k ^ 2 + x) := le_sqrt_of_sq_le (by linarith)
      have := mul_le_mul_of_nonneg_left this hβ.le
      linarith
    · have : √(ξ k ^ 2 + x) ^ 2 = ξ k ^ 2 + x := sq_sqrt (by positivity)
      nlinarith
  have diff : ∀ x, freeEnergy s c ξ V β x - freeEnergy s c ξ V β 0 = x / V - ∑ k ∈ s, c k *
      (2 / β * (log (cosh (β * √(ξ k ^ 2 + x) / 2)) - log (cosh (β * ξ k / 2)))) := by
    intro x
    have h1 : ∑ k ∈ s, c k * (2 / β * log (cosh (β * √(ξ k ^ 2 + 0) / 2)))
        = ∑ k ∈ s, c k * (2 / β * log (cosh (β * ξ k / 2))) :=
      Finset.sum_congr rfl fun k hk => by rw [hroot k hk]
    unfold freeEnergy
    rw [h1, zero_div, zero_sub, sub_neg_eq_add, sub_add, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  constructor
  · rintro ⟨x, hx, h⟩
    by_contra hn
    push Not at hn
    have h1 : ∑ k ∈ s, c k * (2 / β * (log (cosh (β * √(ξ k ^ 2 + x) / 2))
        - log (cosh (β * ξ k / 2)))) ≤ x * response s c ξ β := by
      rw [response, Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨a1, a2, a3⟩ := harg k hk x hx.le
      have h2 := log_cosh_upper a1 a2
      rw [a3] at h2
      calc c k * (2 / β * (log (cosh (β * √(ξ k ^ 2 + x) / 2)) - log (cosh (β * ξ k / 2))))
          ≤ c k * (2 / β * (β ^ 2 * x / 8 * ratio (β * ξ k / 2))) := by
            apply mul_le_mul_of_nonneg_left _ (hc k hk)
            exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = x * (c k * (β / 4 * ratio (β * ξ k / 2))) := by field_simp; ring
    have h3 : x * response s c ξ β ≤ x / V := by
      rw [le_div_iff₀ hV]; nlinarith
    have := diff x
    linarith
  · intro h
    have hcont : Continuous fun x : ℝ => ∑ k ∈ s, c k * (β / 4 * ratio (β * √(ξ k ^ 2 + x) / 2)) := by
      refine continuous_finsetSum _ fun k _ => ?_
      exact continuous_const.mul (continuous_const.mul (ratio_continuous.comp (by fun_prop)))
    have h0 : ∑ k ∈ s, c k * (β / 4 * ratio (β * √(ξ k ^ 2 + 0) / 2)) = response s c ξ β :=
      Finset.sum_congr rfl fun k hk => by rw [hroot k hk]
    have hlt : 1 / V < ∑ k ∈ s, c k * (β / 4 * ratio (β * √(ξ k ^ 2 + 0) / 2)) := by
      rw [h0, div_lt_iff₀ hV]; linarith
    have hev := (hcont.continuousAt (x := (0 : ℝ))).eventually (lt_mem_nhds hlt)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hx : (0 : ℝ) < δ / 2 := by linarith
    refine ⟨δ / 2, hx, ?_⟩
    have h1 := hball (y := δ / 2) (by rw [dist_zero_right, norm_of_nonneg hx.le]; linarith)
    have h2 : δ / 2 * ∑ k ∈ s, c k * (β / 4 * ratio (β * √(ξ k ^ 2 + δ / 2) / 2))
        ≤ ∑ k ∈ s, c k * (2 / β * (log (cosh (β * √(ξ k ^ 2 + δ / 2) / 2))
          - log (cosh (β * ξ k / 2)))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      obtain ⟨a1, a2, a3⟩ := harg k hk (δ / 2) hx.le
      have h3 := log_cosh_lower a1 a2
      rw [a3] at h3
      calc δ / 2 * (c k * (β / 4 * ratio (β * √(ξ k ^ 2 + δ / 2) / 2)))
          = c k * (2 / β * (β ^ 2 * (δ / 2) / 8 * ratio (β * √(ξ k ^ 2 + δ / 2) / 2))) := by
            field_simp; ring
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (hc k hk)
            exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h4 : δ / 2 / V < δ / 2 * ∑ k ∈ s, c k * (β / 4 * ratio (β * √(ξ k ^ 2 + δ / 2) / 2)) := by
      have := mul_lt_mul_of_pos_left h1 hx
      rwa [mul_one_div] at this
    have := diff (δ / 2)
    linarith

/-- There is at most one temperature of formation: below it there is order, above it none. -/
theorem temperature_unique {V βc β : ℝ} (hV : 0 < V) (hβc : 0 < βc) (hβ : 0 < β)
    (hc : ∀ k ∈ s, 0 ≤ c k) (hξ : ∀ k ∈ s, 0 ≤ ξ k) (hpos : ∃ k ∈ s, 0 < c k)
    (h : V * response s c ξ βc = 1) : 1 < V * response s c ξ β ↔ βc < β := by
  have hm := response_strictMono s c ξ hc hξ hpos
  rw [← h, mul_lt_mul_iff_right₀ hV]
  exact hm.lt_iff_lt hβc hβ

/-- The temperature of formation is at most a quarter of the interaction. -/
theorem temperature_bound {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) (hc : ∀ k ∈ s, 0 ≤ c k)
    (hξ : ∀ k ∈ s, 0 ≤ ξ k) (h : 1 ≤ V * response s c ξ β) : 1 / β ≤ V * (∑ k ∈ s, c k) / 4 := by
  have h1 := mul_le_mul_of_nonneg_left (response_le s c ξ hβ.le hc hξ) hV.le
  rw [div_le_iff₀ hβ]
  nlinarith

/-- With a level at zero every attraction, however weak, gives order at some temperature. -/
theorem forms_with_zero_level {V : ℝ} (hV : 0 < V) (hc : ∀ k ∈ s, 0 ≤ c k) (hξ : ∀ k ∈ s, 0 ≤ ξ k)
    {j : K} (hj : j ∈ s) (hcj : 0 < c j) (h0 : ξ j = 0) : ∃ β > 0, 1 < V * response s c ξ β := by
  refine ⟨8 / (V * c j), by positivity, ?_⟩
  have h1 : c j * (8 / (V * c j) / 4 * ratio (8 / (V * c j) * ξ j / 2))
      ≤ response s c ξ (8 / (V * c j)) := by
    refine Finset.single_le_sum (f := fun k => c k * (8 / (V * c j) / 4 *
      ratio (8 / (V * c j) * ξ k / 2))) (fun k hk => ?_) hj
    have h2 : 0 ≤ ratio (8 / (V * c j) * ξ k / 2) := by
      unfold ratio
      split_ifs with h
      · norm_num
      · have hp : 0 ≤ 8 / (V * c j) * ξ k / 2 := by have := hξ k hk; positivity
        have : 0 ≤ tanh (8 / (V * c j) * ξ k / 2) := by
          rcases hp.eq_or_lt with e | e
          · rw [← e, tanh_zero]
          · have := tanh_strict e; rw [tanh_zero] at this; exact this.le
        positivity
    have := hc k hk
    positivity
  have h3 : c j * (8 / (V * c j) / 4 * ratio (8 / (V * c j) * ξ j / 2)) = 2 / V := by
    rw [h0]; simp [ratio]; field_simp; norm_num
  rw [h3] at h1
  have h4 := mul_le_mul_of_nonneg_left h1 hV.le
  rw [mul_div_cancel₀ _ hV.ne'] at h4
  linarith

/-- With all levels away from zero there is a least attraction for order. -/
theorem no_formation_below {V β : ℝ} (hV : 0 < V) (hβ : 0 < β) (hc : ∀ k ∈ s, 0 ≤ c k)
    (hξ : ∀ k ∈ s, 0 < ξ k) (h : V * ∑ k ∈ s, c k / (2 * ξ k) ≤ 1) :
    ¬ 1 < V * response s c ξ β := by
  push Not
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hV.le) h
  refine Finset.sum_le_sum fun k hk => ?_
  rw [response_term (hξ k hk).ne' hβ.ne', div_eq_mul_one_div (c k)]
  apply mul_le_mul_of_nonneg_left _ (hc k hk)
  have := hξ k hk
  exact div_le_div_of_nonneg_right (tanh_lt_one (β * ξ k / 2)).le (by positivity)

end Collective

/-! ## Attraction by deformation, and the capacity of a place -/

/-- A deformation `x` with the stiffness `k`, coupled to `n` charges, lowers the energy by
`l² n² / 2k`. -/
theorem deformation_minimum {k : ℝ} (hk : 0 < k) (l n : ℝ) :
    (∀ x, -(l ^ 2 * n ^ 2 / (2 * k)) ≤ k * x ^ 2 / 2 + l * n * x) ∧
      k * (-(l * n / k)) ^ 2 / 2 + l * n * (-(l * n / k)) = -(l ^ 2 * n ^ 2 / (2 * k)) := by
  constructor
  · intro x
    have h : k * x ^ 2 / 2 + l * n * x + l ^ 2 * n ^ 2 / (2 * k) = (k * x + l * n) ^ 2 / (2 * k) := by
      field_simp; ring
    have : 0 ≤ (k * x + l * n) ^ 2 / (2 * k) := by positivity
    linarith
  · field_simp; ring

/-- The energy of `n` charges at one place with their repulsion `U` and the deformation: `n` single
energies minus `w = l² / k - U` for every pair. -/
theorem binding {k : ℝ} (hk : k ≠ 0) (l U ε n : ℝ) :
    ε * n + U * n * (n - 1) / 2 - l ^ 2 * n ^ 2 / (2 * k)
      = (ε - l ^ 2 / (2 * k)) * n - (l ^ 2 / k - U) * (n * (n - 1) / 2) := by
  field_simp; ring

/-- With `w > 0` and at most `C` charges at a place, no distribution of the charges has a lower energy
than full places. -/
theorem full_place_lowest {ι : Type*} (s : Finset ι) (n : ι → ℕ) {C : ℕ} (hn : ∀ i ∈ s, n i ≤ C)
    {w : ℝ} (hw : 0 ≤ w) (e : ℝ) :
    (∑ i ∈ s, (n i : ℝ)) * (e - w * ((C : ℝ) - 1) / 2)
      ≤ ∑ i ∈ s, (e * n i - w * ((n i : ℝ) * (n i - 1) / 2)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h1 : (n i : ℝ) ≤ C := by exact_mod_cast hn i hi
  have h2 : (0 : ℝ) ≤ n i := Nat.cast_nonneg _
  nlinarith [mul_nonneg (mul_nonneg hw h2) (sub_nonneg.mpr h1)]

/-! ## Places between which the carriers move -/

/-- Taking two places and one pair away does not raise the number of distributions of pairs. -/
theorem choose_pair_le (n k : ℕ) : Nat.choose n k ≤ Nat.choose (n + 2) (k + 1) := by
  have h1 : Nat.choose (n + 2) (k + 1) = Nat.choose (n + 1) k + Nat.choose (n + 1) (k + 1) :=
    Nat.choose_succ_succ (n + 1) k
  have h2 : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) :=
    Nat.choose_succ_succ n k
  omega

/-- The energy of motion `κ` of each place, from two facts: it is at most `3 z t √p`, with `p` the share
of places with a single carrier, and `w p / 4` is at most `κ` plus an entropy term. -/
theorem motion_bound {κ p w z t T : ℝ} (hw : 0 < w) (hT : 0 < T) (hp : 0 ≤ p) (hκ : 0 ≤ κ)
    (h1 : κ ≤ 3 * z * t * √p) (h2 : w * p / 4 ≤ κ + T * log (1 + 2 * exp (-(w / (4 * T))))) :
    κ ≤ 54 * z ^ 2 * t ^ 2 / w + T * exp (-(w / (4 * T))) := by
  set e := exp (-(w / (4 * T))) with he
  have he0 : 0 < e := exp_pos _
  have h3 : log (1 + 2 * e) ≤ 2 * e := by
    have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 * e by positivity)
    linarith
  have h4 : w * p / 4 ≤ κ + 2 * T * e := by nlinarith
  have h5 : κ ^ 2 ≤ 9 * z ^ 2 * t ^ 2 * p := by
    have h6 := mul_self_le_mul_self hκ h1
    have h7 : √p * √p = p := mul_self_sqrt hp
    calc κ ^ 2 = κ * κ := sq κ
      _ ≤ 3 * z * t * √p * (3 * z * t * √p) := h6
      _ = 9 * z ^ 2 * t ^ 2 * (√p * √p) := by ring
      _ = 9 * z ^ 2 * t ^ 2 * p := by rw [h7]
  set a := 36 * z ^ 2 * t ^ 2 / w with ha
  have ha0 : 0 ≤ a := by positivity
  have h8 : κ ^ 2 ≤ a * (κ + 2 * T * e) := by
    have h9 : 9 * z ^ 2 * t ^ 2 * p = a * (w * p / 4) := by rw [ha]; field_simp; ring
    rw [h9] at h5
    exact h5.trans (mul_le_mul_of_nonneg_left h4 ha0)
  have h10 : 54 * z ^ 2 * t ^ 2 / w = 3 / 2 * a := by rw [ha]; ring
  rw [h10]
  have hTe : 0 < T * e := by positivity
  by_contra hc
  push Not at hc
  nlinarith [mul_pos (sub_pos.mpr hc) hTe, mul_nonneg ha0 hTe.le,
    mul_nonneg ha0 (sub_pos.mpr hc).le, sq_nonneg (a / 2 - T * e), sq_nonneg (κ - 3 / 2 * a - T * e)]

/-- With the relation of a film, `T ≤ π κ / 16`, the temperature is at most a number times
`z² t² / w`: a strong attraction alone lowers it. -/
theorem strong_attraction_bound {κ w z t T : ℝ} (hw : 0 < w) (hT : 0 < T)
    (h : κ ≤ 54 * z ^ 2 * t ^ 2 / w + T * exp (-(w / (4 * T)))) (hf : T ≤ π * κ / 16) :
    T ≤ 14 * z ^ 2 * t ^ 2 / w := by
  have he : exp (-(w / (4 * T))) ≤ 1 := exp_le_one_iff.mpr (by
    have : 0 < w / (4 * T) := by positivity
    linarith)
  have h1 : κ ≤ 54 * z ^ 2 * t ^ 2 / w + T := by nlinarith
  have hpi : π < 3.15 := pi_lt_d2
  have hq : 0 ≤ z ^ 2 * t ^ 2 / w := by positivity
  have e1 : 54 * z ^ 2 * t ^ 2 / w = 54 * (z ^ 2 * t ^ 2 / w) := by ring
  have e2 : 14 * z ^ 2 * t ^ 2 / w = 14 * (z ^ 2 * t ^ 2 / w) := by ring
  rw [e1] at h1; rw [e2]
  have h2 : T ≤ π * (54 * (z ^ 2 * t ^ 2 / w) + T) / 16 := by
    have := mul_le_mul_of_nonneg_left h1 pi_pos.le
    linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hpi.le) hq, mul_nonneg (sub_nonneg.mpr hpi.le) hT.le]

end ArithmeticTensor.Formation
