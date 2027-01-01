import Mathlib

/-!
# Mass readout

Node of the theory: `SpacetimePhysics.MassAndInertia`.
-/

namespace AbstractPhysics.SpacetimePhysics.MassAndInertia

section

open Filter Topology Finset

noncomputable def softRelation (k : ℝ) : ℝ := 1 + Real.log (Real.cosh k)

theorem softRelation_rate (k : ℝ) : HasDerivAt softRelation (Real.sinh k / Real.cosh k) k := by
  have := ((Real.hasDerivAt_cosh k).log (Real.cosh_pos k).ne').const_add 1
  exact this

theorem softRelation_second : HasDerivAt (fun k => Real.sinh k / Real.cosh k) 1 0 := by
  have := (Real.hasDerivAt_sinh 0).div (Real.hasDerivAt_cosh 0) (Real.cosh_pos 0).ne'
  convert this using 1
  simp

theorem softRelation_rate_below (k : ℝ) : (Real.sinh k / Real.cosh k) ^ 2 < 1 := by
  have h := Real.cosh_sq k
  have hp := Real.cosh_pos k
  rw [div_pow, div_lt_one (by positivity)]; linarith

theorem softRelation_gap_tends : Tendsto (fun k => 1 - (Real.sinh k / Real.cosh k) ^ 2) atTop (𝓝 0) := by
  have e : ∀ k : ℝ, 1 - (Real.sinh k / Real.cosh k) ^ 2 = (Real.cosh k ^ 2)⁻¹ := fun k => by
    have h := Real.cosh_sq k
    have hp := (Real.cosh_pos k).ne'
    field_simp; linarith
  simp_rw [e]
  apply Tendsto.inv_tendsto_atTop
  refine tendsto_atTop_mono (fun k => ?_) (tendsto_id (α := ℝ))
  have h1 := Real.one_le_cosh k
  have h2 : Real.cosh k = (Real.exp k + Real.exp (-k)) / 2 := Real.cosh_eq k
  have h3 := Real.cosh_sq k
  have h4 : k ≤ Real.cosh k ^ 2 := by
    have := Real.add_one_le_exp k
    have := Real.exp_pos (-k)
    nlinarith [sq_nonneg (Real.cosh k - 1)]
  exact h4

theorem softRelation_rest_relation (a : ℝ) : a * softRelation 0 = a / 1 * 1 ^ 2 := by simp [softRelation]

theorem softRelation_sq_not_first_degree : ¬ ∃ A B : ℝ, ∀ k, softRelation k ^ 2 = A + B * k ^ 2 := by
  rintro ⟨A, B, h⟩
  have h0 := h 0
  have hA : A = 1 := by simp [softRelation] at h0; linarith
  have lo : ∀ k : ℝ, k - Real.log 2 ≤ Real.log (Real.cosh k) := fun k => by
    rw [Real.le_log_iff_exp_le (Real.cosh_pos k), Real.exp_sub, Real.exp_log (by norm_num), Real.cosh_eq]
    have := Real.exp_pos (-k); linarith
  have hi : ∀ k : ℝ, 0 ≤ k → Real.log (Real.cosh k) ≤ k := fun k hk => by
    rw [Real.log_le_iff_le_exp (Real.cosh_pos k), Real.cosh_eq]
    have : Real.exp (-k) ≤ Real.exp k := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hl := Real.log_two_lt_d9
  have a1 := h 10; have a2 := h 100
  have b1 := lo 10; have b2 := hi 100 (by norm_num)
  have b3 : 0 ≤ Real.log (Real.cosh 100) := Real.log_nonneg (Real.one_le_cosh _)
  simp only [softRelation] at a1 a2
  nlinarith

end

end AbstractPhysics.SpacetimePhysics.MassAndInertia

namespace AbstractPhysics.SpacetimePhysics.MassAndInertia

section

open Finset Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The rate of place in any dimension: the derivative of `ω(k) = √(c²‖k‖² + Ω²)` at `k` is the
functional `h ↦ ⟨c² k / ω(k), h⟩`. -/
theorem rate_of_place_space (c Ω : ℝ) (k : E) (hΩ : 0 < Ω) :
    HasFDerivAt (fun κ : E => Real.sqrt (c ^ 2 * ‖κ‖ ^ 2 + Ω ^ 2))
      (innerSL ℝ ((c ^ 2 / Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2)) • k)) k := by
  have hpos : 0 < c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2 := by positivity
  have h1 : HasFDerivAt (fun κ : E => c ^ 2 * ‖κ‖ ^ 2 + Ω ^ 2) (c ^ 2 • (2 • innerSL ℝ k)) k :=
    (((hasStrictFDerivAt_norm_sq k).hasFDerivAt).const_mul (c ^ 2)).add_const (Ω ^ 2)
  have h2 := h1.sqrt hpos.ne'
  convert h2 using 1
  ext h
  simp
  field_simp

/-- The rate of place stays strictly below `c`: `c² − ‖c² k/ω‖² = c² Ω²/ω² > 0`. -/
theorem rate_gap_space (c Ω : ℝ) (k : E) (hΩ : 0 < Ω) (hc : c ≠ 0) :
    c ^ 2 - ‖(c ^ 2 / Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2)) • k‖ ^ 2 = c ^ 2 * Ω ^ 2 / (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2)
    ∧ ‖(c ^ 2 / Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2)) • k‖ ^ 2 < c ^ 2 := by
  have hpos : 0 < c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2 := by positivity
  have hc2 : 0 < c ^ 2 := by positivity
  have e : c ^ 2 - ‖(c ^ 2 / Real.sqrt (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2)) • k‖ ^ 2
      = c ^ 2 * Ω ^ 2 / (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt hpos.le]
    field_simp; ring
  refine ⟨e, ?_⟩
  have : 0 < c ^ 2 * Ω ^ 2 / (c ^ 2 * ‖k‖ ^ 2 + Ω ^ 2) := by positivity
  linarith

end

end AbstractPhysics.SpacetimePhysics.MassAndInertia

namespace AbstractPhysics.SpacetimePhysics.MassAndInertia

section

open Finset Filter Topology

/-- The spectral relation with an additive constant `C/a` in the frequency. -/
noncomputable def omegaC (a c Ω C : ℝ) (κ : ℝ) : ℝ := C / a + Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2)

theorem deriv_omegaC (a c Ω C : ℝ) (hΩ : 0 < Ω) :
    deriv (omegaC a c Ω C) = fun κ => c ^ 2 * κ / Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2) := by
  funext k
  have hpos : 0 < c ^ 2 * k ^ 2 + Ω ^ 2 := by positivity
  have h1 : HasDerivAt (fun κ : ℝ => c ^ 2 * κ ^ 2 + Ω ^ 2) (c ^ 2 * (2 * k)) k := by
    have := ((hasDerivAt_pow 2 k).const_mul (c ^ 2)).add_const (Ω ^ 2)
    simpa using this
  have h2 := (h1.sqrt hpos.ne').const_add (C / a)
  have h3 : HasDerivAt (omegaC a c Ω C) (c ^ 2 * k / Real.sqrt (c ^ 2 * k ^ 2 + Ω ^ 2)) k := by
    have e : c ^ 2 * k / Real.sqrt (c ^ 2 * k ^ 2 + Ω ^ 2)
        = c ^ 2 * (2 * k) / (2 * Real.sqrt (c ^ 2 * k ^ 2 + Ω ^ 2)) := by
      have : Real.sqrt (c ^ 2 * k ^ 2 + Ω ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp
    rw [e]; exact h2
  exact h3.deriv

theorem deriv2_omegaC_zero (a c Ω C : ℝ) (hΩ : 0 < Ω) :
    deriv (deriv (omegaC a c Ω C)) 0 = c ^ 2 / Ω := by
  rw [deriv_omegaC a c Ω C hΩ]
  have h0 : Real.sqrt (c ^ 2 * (0 : ℝ) ^ 2 + Ω ^ 2) = Ω := by
    rw [show c ^ 2 * (0 : ℝ) ^ 2 + Ω ^ 2 = Ω ^ 2 by ring, Real.sqrt_sq hΩ.le]
  have hpos : 0 < c ^ 2 * (0:ℝ) ^ 2 + Ω ^ 2 := by positivity
  have h1 : HasDerivAt (fun κ : ℝ => c ^ 2 * κ ^ 2 + Ω ^ 2) (c ^ 2 * (2 * 0)) 0 := by
    have := ((hasDerivAt_pow 2 (0:ℝ)).const_mul (c ^ 2)).add_const (Ω ^ 2)
    simpa using this
  have hd := h1.sqrt hpos.ne'
  have hn : HasDerivAt (fun κ : ℝ => c ^ 2 * κ) (c ^ 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c ^ 2)
  have h := hn.div hd (by rw [h0]; exact hΩ.ne')
  have h' : HasDerivAt (fun κ : ℝ => c ^ 2 * κ / Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2)) (c ^ 2 / Ω) 0 := by
    convert h using 1
    rw [h0]; field_simp; ring
  exact h'.deriv

/-- The three readings stated on the relation itself (rest energy `a ω(0)`, inertia `a / ω″(0)`, the
constant `c`): the rest energy is `C` plus the inertia times `c²`. The additive constant `C` is not fixed
by the inertia and `c`; `C = 0` is a property of the relation taken, not a consequence of the readings. -/
theorem rest_energy_with_reference (a c Ω C : ℝ) (hΩ : 0 < Ω) (ha : a ≠ 0) (hc : c ≠ 0) :
    a * omegaC a c Ω C 0 = C + a / deriv (deriv (omegaC a c Ω C)) 0 * c ^ 2 := by
  rw [deriv2_omegaC_zero a c Ω C hΩ]
  have h0 : Real.sqrt (c ^ 2 * (0 : ℝ) ^ 2 + Ω ^ 2) = Ω := by
    rw [show c ^ 2 * (0 : ℝ) ^ 2 + Ω ^ 2 = Ω ^ 2 by ring, Real.sqrt_sq hΩ.le]
  unfold omegaC
  rw [h0]; field_simp

/-- M4 with the readings stated on the relations: two branches with one `a`, one `c`, one reference `C`;
the inertias differ exactly when the rest energies differ, and by their difference over `c²`. -/
theorem mass_difference_from_readings (a c Ω₁ Ω₂ C : ℝ) (h₁ : 0 < Ω₁) (h₂ : 0 < Ω₂) (ha : a ≠ 0) (hc : c ≠ 0) :
    a / deriv (deriv (omegaC a c Ω₁ C)) 0 - a / deriv (deriv (omegaC a c Ω₂ C)) 0
      = (a * omegaC a c Ω₁ C 0 - a * omegaC a c Ω₂ C 0) / c ^ 2
    ∧ (a / deriv (deriv (omegaC a c Ω₁ C)) 0 ≠ a / deriv (deriv (omegaC a c Ω₂ C)) 0
        ↔ a * omegaC a c Ω₁ C 0 ≠ a * omegaC a c Ω₂ C 0) := by
  have e1 := rest_energy_with_reference a c Ω₁ C h₁ ha hc
  have e2 := rest_energy_with_reference a c Ω₂ C h₂ ha hc
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  set m1 := a / deriv (deriv (omegaC a c Ω₁ C)) 0
  set m2 := a / deriv (deriv (omegaC a c Ω₂ C)) 0
  rw [e1, e2]
  refine ⟨by field_simp; ring, not_congr ⟨fun h => by rw [h], fun h => ?_⟩⟩
  have : m1 * c ^ 2 = m2 * c ^ 2 := by linarith
  exact mul_right_cancel₀ hc2 this

end

end AbstractPhysics.SpacetimePhysics.MassAndInertia

namespace AbstractPhysics.SpacetimePhysics.MassAndInertia

section

open Filter Topology

theorem rate_of_place (c Ω k : ℝ) (hΩ : 0 < Ω) :
    HasDerivAt (fun κ : ℝ => Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2)) (c ^ 2 * k / Real.sqrt (c ^ 2 * k ^ 2 + Ω ^ 2)) k := by
  have hpos : 0 < c ^ 2 * k ^ 2 + Ω ^ 2 := by positivity
  have h1 : HasDerivAt (fun κ : ℝ => c ^ 2 * κ ^ 2 + Ω ^ 2) (c ^ 2 * (2 * k)) k := by
    have := ((hasDerivAt_pow 2 k).const_mul (c ^ 2)).add_const (Ω ^ 2)
    simpa using this
  have h2 := h1.sqrt hpos.ne'
  convert h2 using 1
  field_simp

theorem inertia_at_rest (c Ω : ℝ) (hΩ : 0 < Ω) :
    HasDerivAt (fun κ : ℝ => c ^ 2 * κ / Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2)) (c ^ 2 / Ω) 0 := by
  have h0 : Real.sqrt (c ^ 2 * (0 : ℝ) ^ 2 + Ω ^ 2) = Ω := by
    rw [show c ^ 2 * (0 : ℝ) ^ 2 + Ω ^ 2 = Ω ^ 2 by ring, Real.sqrt_sq hΩ.le]
  have hd := rate_of_place c Ω 0 hΩ
  have hn : HasDerivAt (fun κ : ℝ => c ^ 2 * κ) (c ^ 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c ^ 2)
  have h := hn.div hd (by rw [h0]; exact hΩ.ne')
  convert h using 1
  rw [h0]; field_simp; ring

theorem rate_gap (c Ω k : ℝ) (hΩ : 0 < Ω) :
    c ^ 2 - (c ^ 2 * k / Real.sqrt (c ^ 2 * k ^ 2 + Ω ^ 2)) ^ 2 = c ^ 2 * Ω ^ 2 / (c ^ 2 * k ^ 2 + Ω ^ 2) := by
  have hpos : 0 < c ^ 2 * k ^ 2 + Ω ^ 2 := by positivity
  rw [div_pow, Real.sq_sqrt hpos.le]; field_simp; ring

theorem rate_gap_tends_to_zero (c Ω : ℝ) (hc : c ≠ 0) :
    Tendsto (fun k : ℝ => c ^ 2 * Ω ^ 2 / (c ^ 2 * k ^ 2 + Ω ^ 2)) atTop (𝓝 0) := by
  have hc2 : 0 < c ^ 2 := by positivity
  have h1 : Tendsto (fun k : ℝ => c ^ 2 * k ^ 2 + Ω ^ 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop (by norm_num)).const_mul_atTop hc2)
  exact h1.const_div_atTop _  |>.congr fun k => rfl

theorem rest_energy_is_mass (a c Ω : ℝ) (hΩ : 0 < Ω) (hc : c ≠ 0) :
    a * Ω = a / (c ^ 2 / Ω) * c ^ 2 := by
  field_simp

theorem mass_difference_preserved (a c Ω₁ Ω₂ : ℝ) (h₁ : 0 < Ω₁) (h₂ : 0 < Ω₂) (ha : a ≠ 0) (hc : c ≠ 0) :
    a / (c ^ 2 / Ω₁) - a / (c ^ 2 / Ω₂) = a * (Ω₁ - Ω₂) / c ^ 2
    ∧ (a / (c ^ 2 / Ω₁) ≠ a / (c ^ 2 / Ω₂) ↔ Ω₁ ≠ Ω₂) := by
  have e : ∀ Ω : ℝ, 0 < Ω → a / (c ^ 2 / Ω) = a * Ω / c ^ 2 := fun Ω h => by field_simp
  rw [e Ω₁ h₁, e Ω₂ h₂]
  refine ⟨by ring, not_congr ⟨fun h => ?_, fun h => by rw [h]⟩⟩
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have := (div_left_inj' hc2).mp h
  exact mul_left_cancel₀ ha this

/-- The relation `ω = (b k² + V)/a`: the rate of place `2bk/a` has the derivative `2b/a` whatever `V`; the
inertia `a/(2b/a) = a²/(2b)` does not see the rest level. -/
theorem rest_level_carries_no_mass (a b V k : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    HasDerivAt (fun κ : ℝ => (b * κ ^ 2 + V) / a) (2 * b * k / a) k
    ∧ HasDerivAt (fun κ : ℝ => 2 * b * κ / a) (2 * b / a) k ∧ a / (2 * b / a) = a ^ 2 / (2 * b) := by
  refine ⟨?_, ?_, by field_simp⟩
  · have := (((hasDerivAt_pow 2 k).const_mul b).add_const V).div_const a
    convert this using 1; simp; ring
  · have := ((hasDerivAt_id k).const_mul (2 * b)).div_const a
    simpa using this

/-- Three readings agree: the charge from the rate of the wave number in an electric field, the inertia
`a²/(2b)` from the relation, and the spacing of the levels in a magnetic field `2b|qB|/a` (the earlier
note on solutions with field strengths): the spacing is `a |qB| / m`. -/
theorem level_spacing_consistent (a b qB : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    2 * b * |qB| / a = a * |qB| / (a ^ 2 / (2 * b)) := by
  field_simp

end

end AbstractPhysics.SpacetimePhysics.MassAndInertia

namespace AbstractPhysics.SpacetimePhysics.MassAndInertia

section

open Filter Topology Finset

/-- Statement 2 of P10 with the inertia READ from the relation (second derivative), not typed in. -/
theorem rest_energy_from_second_derivative (a c Ω : ℝ) (hΩ : 0 < Ω) (hc : c ≠ 0) :
    a * Real.sqrt (c ^ 2 * (0:ℝ) ^ 2 + Ω ^ 2)
      = a / deriv (deriv fun κ : ℝ => Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2)) 0 * c ^ 2 := by
  have h1 : (deriv fun κ : ℝ => Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2))
      = fun κ => c ^ 2 * κ / Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2) :=
    funext fun k => (AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_of_place c Ω k hΩ).deriv
  rw [h1, (AbstractPhysics.SpacetimePhysics.MassAndInertia.inertia_at_rest c Ω hΩ).deriv,
    show c ^ 2 * (0:ℝ) ^ 2 + Ω ^ 2 = Ω ^ 2 by ring, Real.sqrt_sq hΩ.le]
  exact AbstractPhysics.SpacetimePhysics.MassAndInertia.rest_energy_is_mass a c Ω hΩ hc

/-- The rate of place stays strictly below `c` in size (claimed in statement 2, not in the module). -/
theorem rate_below (c Ω k : ℝ) (hΩ : 0 < Ω) (hc : c ≠ 0) :
    (c ^ 2 * k / Real.sqrt (c ^ 2 * k ^ 2 + Ω ^ 2)) ^ 2 < c ^ 2 := by
  have h := AbstractPhysics.SpacetimePhysics.MassAndInertia.rate_gap c Ω k hΩ
  have : 0 < c ^ 2 * Ω ^ 2 / (c ^ 2 * k ^ 2 + Ω ^ 2) := by positivity
  linarith

end

end AbstractPhysics.SpacetimePhysics.MassAndInertia
