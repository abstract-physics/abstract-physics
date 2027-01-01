import Mathlib
import ArithmeticTensor.CoverageCompletion

/-!
# Remaining completions of statements of the topical paper on arithmetic tensor geometry

Clauses and steps of derivations of the paper that the other modules of `ArithmeticTensor` do not
contain, by statement. Where a theorem covers a special case only, its docstring says which.

* ATG.01.T04, ATG.12.T01, ATG.16.C01 — `coefficients_of_tensor_power`: the coefficients of the
  tensor power in the tensor space; `coefficients_of_restriction`: the coefficients of a restriction
  by local linear maps.
* ATG.12.T02 — `rank_eq_of_mutual_restriction`, `rank_block_sum_rectangular`,
  `rank_kronecker_product_rectangular`: the laws of the rank for matrices of any shape;
  `mutual_restriction_with_identity`, `rank_only_evaluation`: the normal form and the uniqueness.
* ATG.13.X01 — `unit_distance_array_posSemidef`, `three_unit_sites_planar`: three sites at mutual
  distance one are planar.
* ATG.02.X02 — `rational_functions_no_prime_of_positive_depth`: part (1), the rational integers in
  the rational functions.
* ATG.15.T01 — `margin_for_D`: the uniform margin for (D).
* ATG.03.C04 — `periodic_exchange_no_net_transfer`, `no_net_power_when_stores_return`,
  `closed_substance_cycle`: the periodic exchange, the return of all stores, the closed substance.
* ATG.03.C06 — `ray_no_earlier_return`: the ray, with a factor that may depend on the time;
  `twoChannelState`, `twoChannelState_values`, `two_channel_reduced_states`,
  `two_channel_joint_state_pure`: the reduced states and the entropy of the two channels together.
* ATG.03.C08 — `balance_of_additive_value`, `hidden_part_bound_of_additive`: the balance from the
  additivity; `diagonal_example_small_and_large_scale`: the two limits of the example.
* ATG.04.C02 — `standing_wave_energies_between_nodal_planes`: any two nodal planes.
* ATG.04.C07 — `conductance_of_counts`, `plateau_conductance_real`: any charge carried.
* ATG.07.C01 — `rate_of_form_along_field`, `three_fields_are_motions`: the criterion for a motion;
  `rotation_of_rates`, `rotation_moves_before_full_circle`, `turns_none_before_full_circle`: from
  the rates to the rotations, none of which returns before the full circle.
* ATG.09.T04 — `sum_over_blocks_convex`, `common_volume_convex`,
  `opposite_law_no_sum_over_blocks`: part (5).
* ATG.10.C01 — `state_unchanged_iff_coherent_labels`, `coherent_labels_of_output`: coherent labels
  for several turns, and part (1).
* ATG.10.C03 — `conjugate_of_label`: the conjugate of the label in (1);
  `strength_downward_tendsto_zero`: the limit downward in (2); `window_strength_limits`: part (3).
* ATG.10.C04 — `two_lines_bound_with_label_zero`: the inequality with a line at the label zero.
* ATG.10.T04 — `operation_characters`: the characters of the operations of (1) and (2).
* ATG.10.C06 — `strength_step_every_label`: part (2) for every label; `rates_close_strengths_not`:
  part (4).
* ATG.10.T06 — `finite_index_lattice_has_basis`: part (1) for every lattice of finite index;
  `comb_reading_summed_round_ring`: the reading summed round the ring in (3).
-/

open Filter Topology
open scoped BigOperators

namespace ArithmeticTensor.CoverageRemainder

/-! ## ATG.13.X01: three sites at mutual distance one are planar -/

/-- ATG.13.X01: for any number of sites at mutual distance one the array `B`, with the diagonal `1`
and the other entries `1/2`, is positive semidefinite. -/
theorem unit_distance_array_posSemidef (m : ℕ) :
    (Matrix.of fun i j : Fin m => if i = j then (1 : ℝ) else 1 / 2).PosSemidef := by
  have h : (Matrix.of fun i j : Fin m => if i = j then (1 : ℝ) else 1 / 2)
      = (1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)
        + (1 / 2 : ℝ) • Matrix.vecMulVec (fun _ => (1 : ℝ)) (star fun _ => (1 : ℝ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.vecMulVec_apply]; norm_num
    · simp [Matrix.vecMulVec_apply, hij]
  rw [h]
  exact (Matrix.PosSemidef.one.smul (by norm_num)).add
    ((Matrix.posSemidef_vecMulVec_self_star _).smul (by norm_num))

/-- ATG.13.X01, three sites: the array of three sites at mutual distance one is positive
semidefinite of rank at most two, and so, by the criterion of ATG.13.T02 (3), three points of the
plane have the mutual distance one. -/
theorem three_unit_sites_planar :
    (Matrix.of fun i j : Fin 2 => if i = j then (1 : ℝ) else 1 / 2).PosSemidef ∧
    (Matrix.of fun i j : Fin 2 => if i = j then (1 : ℝ) else 1 / 2).rank ≤ 2 ∧
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 2), ∀ i j, dist (x i) (x j) = if i = j then 0 else 1 := by
  have hr : (Matrix.of fun i j : Fin 2 => if i = j then (1 : ℝ) else 1 / 2).rank ≤ 2 :=
    (Matrix.rank_le_card_width _).trans (by simp)
  refine ⟨unit_distance_array_posSemidef 2, hr, ?_⟩
  refine (CoverageFurther.planar_realization_iff (m := 2) (fun i j => if i = j then 0 else 1)
    (fun i j => by split_ifs <;> norm_num) (fun i j => by simp [eq_comm]) (fun i => by simp)).mpr ?_
  have hB : (Matrix.of fun i j : Fin 2 =>
      ((if i.succ = (0 : Fin 3) then (0 : ℝ) else 1) ^ 2
        + (if j.succ = (0 : Fin 3) then (0 : ℝ) else 1) ^ 2
        - (if i.succ = j.succ then (0 : ℝ) else 1) ^ 2) / 2)
      = Matrix.of fun i j : Fin 2 => if i = j then (1 : ℝ) else 1 / 2 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Fin.succ_ne_zero]
    · simp [Fin.succ_ne_zero, hij]
  rw [hB]
  exact ⟨unit_distance_array_posSemidef 2, hr⟩

/-! ## ATG.03.C04: exchange without net transfer, and the closed working substance -/

/-- ATG.03.C04, the periodic exchange: two stores with the directed flow `J₀ sin ω t` from the first
to the second (a negative value is a flow backward) and no external power, with the energies
`A + (J₀/ω) cos ω t` and `B - (J₀/ω) cos ω t`, obey the balance of the stores; the total is constant;
both energies return after the period `2π/ω`; the transfer in a period is zero; and for `J₀ ≠ 0` the
energy of the first store is not constant. -/
theorem periodic_exchange_no_net_transfer {A B J₀ ω : ℝ} (hω : ω ≠ 0) :
    (∀ t : ℝ, HasDerivAt (fun s => A + J₀ / ω * Real.cos (ω * s)) (-(J₀ * Real.sin (ω * t))) t ∧
      HasDerivAt (fun s => B - J₀ / ω * Real.cos (ω * s)) (J₀ * Real.sin (ω * t)) t) ∧
    (∀ t : ℝ, (A + J₀ / ω * Real.cos (ω * t)) + (B - J₀ / ω * Real.cos (ω * t)) = A + B) ∧
    (∀ t : ℝ, A + J₀ / ω * Real.cos (ω * (t + 2 * Real.pi / ω)) = A + J₀ / ω * Real.cos (ω * t)) ∧
    (∀ t : ℝ, ∫ s in t..(t + 2 * Real.pi / ω), J₀ * Real.sin (ω * s) = 0) ∧
    (J₀ ≠ 0 → A + J₀ / ω * Real.cos (ω * 0) ≠ A + J₀ / ω * Real.cos (ω * (Real.pi / ω))) := by
  have hd : ∀ t : ℝ,
      HasDerivAt (fun s => J₀ / ω * Real.cos (ω * s)) (-(J₀ * Real.sin (ω * t))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h2 := (h1.cos).const_mul (J₀ / ω)
    refine h2.congr_deriv ?_
    field_simp
  have hper : ∀ t : ℝ, Real.cos (ω * (t + 2 * Real.pi / ω)) = Real.cos (ω * t) := by
    intro t
    have : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by field_simp
    rw [this, Real.cos_add_two_pi]
  refine ⟨fun t => ⟨(hd t).const_add A, ?_⟩, fun t => by ring, fun t => by rw [hper], ?_, ?_⟩
  · have := ((hd t).const_sub B)
    simpa using this
  · intro t
    have hint : ∫ s in t..(t + 2 * Real.pi / ω), J₀ * Real.sin (ω * s)
        = (-(J₀ / ω * Real.cos (ω * (t + 2 * Real.pi / ω)))) - (-(J₀ / ω * Real.cos (ω * t))) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s => -(J₀ / ω * Real.cos (ω * s))) (fun s _ => ?_) ?_
      · have h5 := (hd s).neg
        rw [neg_neg] at h5
        exact h5
      · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [hint, hper]; ring
  · intro hJ h
    have h1 : ω * (Real.pi / ω) = Real.pi := by field_simp
    rw [h1, mul_zero, Real.cos_zero, Real.cos_pi] at h
    have : J₀ / ω = 0 := by linarith
    rcases div_eq_zero_iff.mp this with h2 | h2
    · exact hJ h2
    · exact hω h2

/-- ATG.03.C04, the return of all stores: if the stores obey the balance
`Ė_i = ∑_j (J_ji - J_ij) + P_i` with continuous external powers and every store has returned after
the time `τ`, the net external input over that time is zero; so with no net input there is no net
output. -/
theorem no_net_power_when_stores_return {ι : Type*} [Fintype ι] (E P : ι → ℝ → ℝ)
    (J : ι → ι → ℝ → ℝ) (hP : ∀ i, Continuous (P i))
    (hE : ∀ i t, HasDerivAt (E i) (∑ j, (J j i t - J i j t) + P i t) t) {τ : ℝ}
    (hret : ∀ i, E i τ = E i 0) :
    ∫ t in (0 : ℝ)..τ, ∑ i, P i t = 0 := by
  have hsum : ∀ t, HasDerivAt (fun s => ∑ i, E i s) (∑ i, P i t) t := by
    intro t
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hE i t)
    refine h.congr_deriv ?_
    rw [Finset.sum_add_distrib]
    have := ArithmeticTensor.internal_flows_cancel (fun i j => J i j t)
    rw [this, zero_add]
  have hc : Continuous fun t => ∑ i, P i t := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hsum t) (hc.intervalIntegrable _ _)]
  simp [hret]

/-- ATG.03.C04, a closed working substance with no other channel: from `ΔU = Q - W`, a cycle, in
which the internal energy returns, has the work done equal to the heat received. -/
theorem closed_substance_cycle {U₀ U₁ Q W : ℝ} (h : U₁ - U₀ = Q - W) (hcycle : U₁ = U₀) : W = Q := by
  linarith

/-! ## ATG.03.C06: the ray, with a factor that may depend on the time -/

/-- ATG.03.C06 (3): the ray of the solution with the components `cos θ`, `-i sin θ` does not return
after a step `τ` of `θ` with `0 < τ < π`, even with a factor that depends on the time: there is a
time (the start, `θ = 0`) at which the state after the step is no multiple of the state before. With
the return after `π` this makes `π/ω` the least period of the ray. -/
theorem ray_no_earlier_return {τ : ℝ} (h0 : 0 < τ) (hπ : τ < Real.pi) :
    ¬ ∀ θ : ℝ, ∃ c : ℂ, (Real.cos (θ + τ) : ℂ) = c * Real.cos θ ∧
      -Complex.I * (Real.sin (θ + τ) : ℂ) = c * (-Complex.I * Real.sin θ) := by
  intro h
  obtain ⟨c, -, h2⟩ := h 0
  have h3 : Complex.sin τ = 0 := by simpa using h2
  have hs : Real.sin τ = 0 := by exact_mod_cast h3
  exact (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne' hs

/-! ## ATG.03.C08: the balance from additivity -/

/-- ATG.03.C08, first sentence of the proof: a value that adds on products and agrees on the two
sides of `U ⊗ A^{⊗ n} ≃ V ⊗ B^{⊗ n}` balances as `L(U) + n L(A) = L(V) + n L(B)`. The tensors with
their product are any monoid. -/
theorem balance_of_additive_value {M : Type*} [Monoid M] (L : M → ℝ)
    (hL : ∀ a b, L (a * b) = L a + L b) (U V A B : M) (n : ℕ)
    (h : L (U * A ^ n) = L (V * B ^ n)) : L U + n * L A = L V + n * L B := by
  rw [hL, hL, Coverage.additive_on_powers L hL, Coverage.additive_on_powers L hL] at h
  exact h

/-- ATG.03.C08, the two inequalities from additivity: let the losses `L i`, one for each prime and
scale chosen, add on products, be non-negative, and agree on the two sides of
`U ⊗ A^{⊗ n} ≃ V ⊗ B^{⊗ n}`, and let the sums of the losses of `U` and of `V` over the scales be
at most `a` and `b`. Then `n ∑ max(d, 0)/λ ≤ b` and `n ∑ max(-d, 0)/λ ≤ a`, `d = L(A) - L(B)`. -/
theorem hidden_part_bound_of_additive {M ι : Type*} [Monoid M] (s : Finset ι) (L : ι → M → ℝ)
    (l : ι → ℝ) (hl : ∀ i ∈ s, 0 < l i) (hL : ∀ i ∈ s, ∀ x y, L i (x * y) = L i x + L i y)
    (hnonneg : ∀ i ∈ s, ∀ x, 0 ≤ L i x) (U V A B : M) (n : ℕ)
    (h : ∀ i ∈ s, L i (U * A ^ n) = L i (V * B ^ n)) {a b : ℝ}
    (ha : ∑ i ∈ s, L i U / l i ≤ a) (hb : ∑ i ∈ s, L i V / l i ≤ b) :
    n * ∑ i ∈ s, max (L i A - L i B) 0 / l i ≤ b ∧
      n * ∑ i ∈ s, max (L i B - L i A) 0 / l i ≤ a := by
  have hpow : ∀ i ∈ s, ∀ x : M, ∀ k : ℕ, L i (x ^ k) = k * L i x := by
    intro i hi x k
    induction k with
    | zero =>
      have := hL i hi 1 1
      rw [mul_one] at this
      simp; linarith
    | succ k ih => rw [pow_succ, hL i hi, ih]; push_cast; ring
  refine FurtherDerivations.hidden_part_bound s (fun i => L i A) (fun i => L i B) (fun i => L i U)
    (fun i => L i V) l n a b hl (fun i hi => ?_) (Nat.cast_nonneg n) (fun i hi => hnonneg i hi U)
    (fun i hi => hnonneg i hi V) ha hb
  have := h i hi
  rw [hL i hi, hL i hi, hpow i hi, hpow i hi] at this
  exact this

/-! ## ATG.04.C02: nodal planes any number of half waves apart -/

/-- ATG.04.C02, any two nodal planes: for the standing wave `E = E₀ cos kz cos ωt`,
`B = (E₀/c) sin kz sin ωt` the planes `z = (j - 1/2) π / k`, `j` an integer, are nodal planes of `E`;
between the planes of `j₁` and `j₂`, with `ε = 1/(κ c²)`, the electric and the magnetic energy for
the unit of area are `U cos² ωt` and `U sin² ωt`, `U = (j₂ - j₁) ε E₀² π / (4k)`, and their sum is
`U` at every time. -/
theorem standing_wave_energies_between_nodal_planes {E0 c k κ ω ε : ℝ} (hc : c ≠ 0) (hk : k ≠ 0)
    (hκ : κ ≠ 0) (hε : ε = 1 / (κ * c ^ 2)) (j₁ j₂ : ℤ) :
    (∀ (j : ℤ) (t : ℝ), E0 * Real.cos (k * (((j : ℝ) - 1 / 2) * Real.pi / k)) * Real.cos (ω * t) = 0) ∧
    (∀ t : ℝ,
      ∫ z in (((j₁ : ℝ) - 1 / 2) * Real.pi / k)..(((j₂ : ℝ) - 1 / 2) * Real.pi / k),
          ε / 2 * (E0 * Real.cos (k * z) * Real.cos (ω * t)) ^ 2
        = ((j₂ : ℝ) - j₁) * ε * E0 ^ 2 * Real.pi / (4 * k) * Real.cos (ω * t) ^ 2 ∧
      ∫ z in (((j₁ : ℝ) - 1 / 2) * Real.pi / k)..(((j₂ : ℝ) - 1 / 2) * Real.pi / k),
          1 / (2 * κ) * (E0 / c * Real.sin (k * z) * Real.sin (ω * t)) ^ 2
        = ((j₂ : ℝ) - j₁) * ε * E0 ^ 2 * Real.pi / (4 * k) * Real.sin (ω * t) ^ 2 ∧
      ((j₂ : ℝ) - j₁) * ε * E0 ^ 2 * Real.pi / (4 * k) * Real.cos (ω * t) ^ 2
          + ((j₂ : ℝ) - j₁) * ε * E0 ^ 2 * Real.pi / (4 * k) * Real.sin (ω * t) ^ 2
        = ((j₂ : ℝ) - j₁) * ε * E0 ^ 2 * Real.pi / (4 * k)) := by
  have harg : ∀ j : ℤ, k * (((j : ℝ) - 1 / 2) * Real.pi / k) = j * Real.pi - Real.pi / 2 := by
    intro j; field_simp
  have hsin2 : ∀ j : ℤ, Real.sin (2 * (k * (((j : ℝ) - 1 / 2) * Real.pi / k))) = 0 := by
    intro j
    rw [harg]
    have : 2 * ((j : ℝ) * Real.pi - Real.pi / 2) = ((2 * j - 1 : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [this]; exact Real.sin_int_mul_pi _
  have hcos : ∀ j : ℤ, Real.cos (k * (((j : ℝ) - 1 / 2) * Real.pi / k)) = 0 := by
    intro j
    rw [harg, Real.cos_sub_pi_div_two]; exact Real.sin_int_mul_pi j
  -- antiderivatives of `cos²(kz)` and `sin²(kz)`
  have hdc : ∀ z : ℝ, HasDerivAt (fun y => y / 2 + Real.sin (2 * (k * y)) / (4 * k))
      (Real.cos (k * z) ^ 2) z := by
    intro z
    have h1 : HasDerivAt (fun y : ℝ => 2 * (k * y)) (2 * k) z := by
      simpa using ((hasDerivAt_id z).const_mul k).const_mul 2
    have h2 := ((h1.sin).div_const (4 * k))
    have h3 := ((hasDerivAt_id z).div_const 2).add h2
    refine h3.congr_deriv ?_
    rw [Real.cos_sq (k * z)]; field_simp; ring
  have hds : ∀ z : ℝ, HasDerivAt (fun y => y / 2 - Real.sin (2 * (k * y)) / (4 * k))
      (Real.sin (k * z) ^ 2) z := by
    intro z
    have h1 : HasDerivAt (fun y : ℝ => 2 * (k * y)) (2 * k) z := by
      simpa using ((hasDerivAt_id z).const_mul k).const_mul 2
    have h2 := ((h1.sin).div_const (4 * k))
    have h3 := ((hasDerivAt_id z).div_const 2).sub h2
    refine h3.congr_deriv ?_
    rw [Real.sin_sq (k * z), Real.cos_sq (k * z)]; field_simp; ring
  have hIc : ∫ z in (((j₁ : ℝ) - 1 / 2) * Real.pi / k)..(((j₂ : ℝ) - 1 / 2) * Real.pi / k),
      Real.cos (k * z) ^ 2 = ((j₂ : ℝ) - j₁) * Real.pi / (2 * k) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hdc z)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hsin2, hsin2]
    field_simp; ring
  have hIs : ∫ z in (((j₁ : ℝ) - 1 / 2) * Real.pi / k)..(((j₂ : ℝ) - 1 / 2) * Real.pi / k),
      Real.sin (k * z) ^ 2 = ((j₂ : ℝ) - j₁) * Real.pi / (2 * k) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hds z)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hsin2, hsin2]
    field_simp; ring
  refine ⟨fun j t => by rw [hcos]; ring, fun t => ⟨?_, ?_, ?_⟩⟩
  · have : ∀ z : ℝ, ε / 2 * (E0 * Real.cos (k * z) * Real.cos (ω * t)) ^ 2
        = (ε / 2 * E0 ^ 2 * Real.cos (ω * t) ^ 2) * Real.cos (k * z) ^ 2 := fun z => by ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, hIc]; field_simp; ring
  · have : ∀ z : ℝ, 1 / (2 * κ) * (E0 / c * Real.sin (k * z) * Real.sin (ω * t)) ^ 2
        = (1 / (2 * κ) * (E0 / c) ^ 2 * Real.sin (ω * t) ^ 2) * Real.sin (k * z) ^ 2 :=
      fun z => by ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, hIs, hε]; field_simp; ring
  · have := Real.sin_sq_add_cos_sq (ω * t)
    linear_combination ((j₂ : ℝ) - j₁) * ε * E0 ^ 2 * Real.pi / (4 * k) * this

/-! ## ATG.04.C07: the conductance for any charge carried -/

/-- ATG.04.C07, the ratio of the proof for any counts: let the flux grow by `φ ≠ 0` periods `h/e` in
the time `τ`, the counts changing by `N` with `K N = φ t`, `K` invertible, so that the charge carried
is `e t·N`, of either sign and not necessarily a whole number of charges. Then the ratio of the mean
current `e t·N/τ` to the voltage `φ (h/e)/τ` is `(tᵀ K⁻¹ t) e²/h`. -/
theorem conductance_of_counts {r : ℕ} (K : Matrix (Fin r) (Fin r) ℝ) (hK : K.det ≠ 0)
    (t N : Fin r → ℝ) {e h τ φ : ℝ} (he : e ≠ 0) (hh : h ≠ 0) (hτ : τ ≠ 0) (hφ : φ ≠ 0)
    (hN : K.mulVec N = φ • t) :
    (e * (t ⬝ᵥ N) / τ) / (φ * (h / e) / τ) = (t ⬝ᵥ K⁻¹.mulVec t) * (e ^ 2 / h) := by
  have hdet : IsUnit K.det := isUnit_iff_ne_zero.mpr hK
  have hN' : N = φ • K⁻¹.mulVec t := by
    have := congrArg (K⁻¹.mulVec) hN
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K hdet, Matrix.one_mulVec,
      Matrix.mulVec_smul] at this
    exact this
  rw [hN', dotProduct_smul, smul_eq_mul]
  field_simp

/-- ATG.04.C07, the ratio for a real charge: when the charge `x e` has crossed, `x` any real number,
while the flux grew by `φ ≠ 0` periods in the time `τ`, the ratio of the mean current to the voltage
is `x/φ` in the units `e²/h`. -/
theorem plateau_conductance_real {e h τ x φ : ℝ} (he : e ≠ 0) (hh : h ≠ 0) (hτ : τ ≠ 0)
    (hφ : φ ≠ 0) : (x * e / τ) / (φ * (h / e) / τ) = (x / φ) * (e ^ 2 / h) := by
  field_simp

/-! ## ATG.07.C01: the criterion for a motion, and the rotations by an angle -/

section ScaleTurns

open ArithmeticTensor.ScaleModel

/-- ATG.07.C01, the criterion with which the proof begins: when a point with the scale coordinate
`z ≠ 0` moves with the rate `ζ` of that coordinate and a displacement `v` is carried along with the
rate `w` (`w = Dξ v`, `ζ = ξ^z` for a field `ξ`), the form `η(v, v) / z²` changes at the rate
`2 (z η(v, w) - ζ η(v, v)) / z³`; so the rate vanishes exactly when `z η(v, Dξ v) = ξ^z η(v, v)`.
The motion is taken to the first order in the parameter, which is all that the rate involves. -/
theorem rate_of_form_along_field (v w : P) {z : ℝ} (ζ : ℝ) (hz : z ≠ 0) :
    HasDerivAt (fun ε : ℝ => B (mv v w ε) (mv v w ε) / (z + ε * ζ) ^ 2)
      (2 * (z * B v w - ζ * B v v) / z ^ 3) 0 ∧
    (2 * (z * B v w - ζ * B v v) / z ^ 3 = 0 ↔ z * B v w = ζ * B v v) := by
  constructor
  · have hnum : HasDerivAt (fun ε : ℝ => B (mv v w ε) (mv v w ε)) (2 * B v w) 0 := by
      have h := hasDerivAt_aux (B v v) (2 * B v w) (B w w)
      have he : (fun ε : ℝ => B (mv v w ε) (mv v w ε))
          = fun ε : ℝ => B v v + ε * (2 * B v w) + ε ^ 2 * B w w := by
        funext ε; simp only [B, mv]; ring
      rw [he]; exact h
    have hden : HasDerivAt (fun ε : ℝ => (z + ε * ζ) ^ 2) (2 * z * ζ) 0 := by
      have h1 : HasDerivAt (fun ε : ℝ => z + ε * ζ) ζ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ζ).const_add z
      have h2 := h1.pow 2
      refine h2.congr_deriv ?_
      simp
    have hne : (z + (0 : ℝ) * ζ) ^ 2 ≠ 0 := by simpa using hz
    have h := hnum.div hden hne
    refine h.congr_deriv ?_
    simp only [B, mv, zero_mul, add_zero]
    field_simp
  · have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
    rw [div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · linarith
      · exact absurd h hz3
    · intro h; left; linarith

/-- ATG.07.C01 (1): along each of the three fields `T_ts`, `T_xs`, `T_x` the rate of change of the
form `η(v, v) / z²` vanishes, at every point with `z ≠ 0` and for every displacement `v`. -/
theorem three_fields_are_motions (p v : P) (hz : p.z ≠ 0) :
    HasDerivAt (fun ε : ℝ => B (mv v (dH p v) ε) (mv v (dH p v) ε) / (p.z + ε * (H p).z) ^ 2) 0 0 ∧
    HasDerivAt (fun ε : ℝ => B (mv v (dK p v) ε) (mv v (dK p v) ε) / (p.z + ε * (K p).z) ^ 2) 0 0 ∧
    HasDerivAt (fun ε : ℝ => B (mv v (dJ p v) ε) (mv v (dJ p v) ε) / (p.z + ε * (J p).z) ^ 2) 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := rate_of_form_along_field v (dH p v) (H p).z hz
    exact h.1.congr_deriv (h.2.mpr (H_motion p v))
  · have h := rate_of_form_along_field v (dK p v) (K p).z hz
    exact h.1.congr_deriv (h.2.mpr (K_motion p v))
  · have h := rate_of_form_along_field v (dJ p v) (J p).z hz
    exact h.1.congr_deriv (h.2.mpr (J_motion p v))

/-- ATG.07.C01 (2), from the rates to the rotations: two coordinates with the rates `U̇ = -T`,
`Ṫ = U` (those of `H_turns`; correspondingly for the other two planes) are, after the parameter `φ`,
the rotation by the angle `φ` of their values at the start. -/
theorem rotation_of_rates (U T : ℝ → ℝ) (hU : ∀ φ, HasDerivAt U (-T φ) φ)
    (hT : ∀ φ, HasDerivAt T (U φ) φ) (φ : ℝ) :
    U φ = Real.cos φ * U 0 - Real.sin φ * T 0 ∧ T φ = Real.sin φ * U 0 + Real.cos φ * T 0 := by
  have hf : ∀ x, HasDerivAt (fun x => Real.cos x * U x + Real.sin x * T x) 0 x := by
    intro x
    have h := ((Real.hasDerivAt_cos x).mul (hU x)).add ((Real.hasDerivAt_sin x).mul (hT x))
    exact h.congr_deriv (by ring)
  have hg : ∀ x, HasDerivAt (fun x => -Real.sin x * U x + Real.cos x * T x) 0 x := by
    intro x
    have h := (((Real.hasDerivAt_sin x).neg).mul (hU x)).add ((Real.hasDerivAt_cos x).mul (hT x))
    exact h.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hf0 := is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt)
    (fun x => (hf x).deriv) φ 0
  have hg0 := is_const_of_deriv_eq_zero (fun x => (hg x).differentiableAt)
    (fun x => (hg x).deriv) φ 0
  simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, neg_zero, zero_add]
    at hf0 hg0
  have hcs := Real.sin_sq_add_cos_sq φ
  constructor
  · rw [← hf0, ← hg0]; linear_combination (-U φ) * hcs
  · rw [← hf0, ← hg0]; linear_combination (-T φ) * hcs

/-- ATG.07.C01 (2), none before the full circle: a rotation by an angle `φ` with `0 < φ < 2π`
moves every vector of its plane other than zero. -/
theorem rotation_moves_before_full_circle {a b φ : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) (h0 : 0 < φ)
    (h2 : φ < 2 * Real.pi) :
    ¬ (Real.cos φ * a - Real.sin φ * b = a ∧ Real.sin φ * a + Real.cos φ * b = b) := by
  rintro ⟨h1, h3⟩
  have hc : (Real.cos φ - 1) * (a ^ 2 + b ^ 2) = 0 := by
    linear_combination a * h1 + b * h3
  have hc1 : Real.cos φ = 1 := by
    rcases mul_eq_zero.mp hc with h | h
    · linarith
    · exact absurd h hab
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) h2).mp hc1
  exact h0.ne' this

/-- ATG.07.C01 (2), on the quadric: at every point of the model the coordinates `(U, T)` are not
both zero, so the turn `T_ts` moves every point of the model before the full circle; and there are
points of the model at which `(X₁, V)`, respectively `(X₂, X₃)`, are not both zero, so that neither
of the other two turns is the identity before the full circle. -/
theorem turns_none_before_full_circle :
    (∀ p : P, p.z ≠ 0 → (uz p / p.z) ^ 2 + (p.t / p.z) ^ 2 ≠ 0) ∧
    (∃ p : P, p.z ≠ 0 ∧ (p.x / p.z) ^ 2 + (vz p / p.z) ^ 2 ≠ 0) ∧
    (∃ p : P, p.z ≠ 0 ∧ (p.y / p.z) ^ 2 + (p.w / p.z) ^ 2 ≠ 0) := by
  refine ⟨fun p hz => ?_, ⟨⟨0, 1, 0, 0, 1⟩, by norm_num, by norm_num [vz]⟩,
    ⟨⟨0, 0, 1, 0, 1⟩, by norm_num, by norm_num⟩⟩
  have hq := quadric p hz
  have : 1 ≤ (uz p / p.z) ^ 2 + (p.t / p.z) ^ 2 := by
    nlinarith [sq_nonneg (p.x / p.z), sq_nonneg (p.y / p.z), sq_nonneg (p.w / p.z),
      sq_nonneg (vz p / p.z)]
  linarith

end ScaleTurns

/-! ## ATG.10.C01: coherent labels for several turns -/

section CoherentSeveralTurns

open ArithmeticTensor.ManyLabels ArithmeticTensor.CoverageFurther

variable {ι : Type*} [Fintype ι]

/-- ATG.10.C01 (1), the step for several turns (ATG.05.T01 (1) is the case of one turn): let the
quantities be sums of quantities with a label in `ℤ^r`, a turn `θ` multiplying a quantity of the
label `n` by the factor of `n`. Then a turn leaves the state `ω` unchanged exactly when every
coherent label, a label of some quantity with a mean other than zero, is trivial on it. -/
theorem state_unchanged_iff_coherent_labels {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : (ι → ℤ) → Submodule ℂ V) (hL : ⨆ n, L n = ⊤) (α : (ι → ℝ) → V →ₗ[ℂ] V)
    (hα : ∀ θ n, ∀ a ∈ L n, α θ a = turnFactor n θ • a) (ω : V →ₗ[ℂ] ℂ) (θ : ι → ℝ) :
    (∀ a, ω (α θ a) = ω a) ↔ ∀ n, (∃ a ∈ L n, ω a ≠ 0) → Fixes θ n := by
  constructor
  · rintro h n ⟨a, ha, h0⟩
    have h1 := h a
    rw [hα θ n a ha, map_smul, smul_eq_mul] at h1
    rw [← turnFactor_eq_one_iff]
    exact mul_right_cancel₀ h0 (by rw [h1, one_mul])
  · intro h a
    have ha : a ∈ ⨆ n, L n := hL ▸ Submodule.mem_top
    induction ha using Submodule.iSup_induction' with
    | mem n x hx =>
      rw [hα θ n x hx, map_smul, smul_eq_mul]
      by_cases h0 : ω x = 0
      · rw [h0, mul_zero]
      · rw [(turnFactor_eq_one_iff n θ).mpr (h n ⟨x, hx, h0⟩)]; simp
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- ATG.10.C01 (1): under CP, by which every turn that leaves unchanged the pump, with the lattice
`G`, and the material, with the lattice `M`, leaves unchanged the coherent state `ω` of what leaves,
every coherent label of what leaves lies in `G + M`. -/
theorem coherent_labels_of_output [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (L : (ι → ℤ) → Submodule ℂ V) (hL : ⨆ n, L n = ⊤) (α : (ι → ℝ) → V →ₗ[ℂ] V)
    (hα : ∀ θ n, ∀ a ∈ L n, α θ a = turnFactor n θ • a) (ω : V →ₗ[ℂ] ℂ)
    (G M : AddSubgroup (ι → ℤ))
    (hCP : ∀ θ : ι → ℝ, (∀ m ∈ G, Fixes θ m) → (∀ m ∈ M, Fixes θ m) → ∀ a, ω (α θ a) = ω a)
    (n : ι → ℤ) (hn : ∃ a ∈ L n, ω a ≠ 0) : n ∈ G ⊔ M := by
  rw [← CoverageCompletion.labels_trivial_on_common_returns]
  intro θ hG hM
  exact (state_unchanged_iff_coherent_labels L hL α hα ω θ).mp (hCP θ hG hM) n hn

end CoherentSeveralTurns

/-! ## ATG.10.C03: the conjugate of the label, and the limit downward -/

/-- ATG.10.C03 (1), the conjugate of the label: for a step with `b² = t b + 1` and `m = μ + ν b`
with rational `μ`, `ν`, the label of the step `n` divided by `c₀`, `(t³ + 2t) m b^{3n+3}`, is
`μ₁ + ν₁ b` with rational `μ₁`, `ν₁`, and the same expression at the other root `b' = -1/b` is
`(t³ + 2t) m' b'^{3n+3}`, `m' = μ + ν b'`: this is the conjugate of the label. The step `n` is any
whole number. -/
theorem conjugate_of_label (b : ℝ) (t : ℤ) (h : b ^ 2 = t * b + 1) (μ ν : ℚ) (n : ℤ) :
    ∃ μ₁ ν₁ : ℚ,
      ((t : ℝ) ^ 3 + 2 * t) * (μ + ν * b) * b ^ (3 * n + 3) = μ₁ + ν₁ * b ∧
      ((t : ℝ) ^ 3 + 2 * t) * (μ + ν * (-1 / b)) * (-1 / b) ^ (3 * n + 3) = μ₁ + ν₁ * (-1 / b) := by
  -- the same rational expression at every root of the equation of the step
  have key : ∀ k : ℤ, ∀ μ ν : ℚ, ∃ μ₁ ν₁ : ℚ, ∀ x : ℝ, x ^ 2 = t * x + 1 →
      ((μ : ℝ) + ν * x) * x ^ k = μ₁ + ν₁ * x := by
    have hx0 : ∀ x : ℝ, x ^ 2 = t * x + 1 → x ≠ 0 := by
      rintro x hx rfl; norm_num at hx
    have up : ∀ k : ℕ, ∀ μ ν : ℚ, ∃ μ₁ ν₁ : ℚ, ∀ x : ℝ, x ^ 2 = t * x + 1 →
        ((μ : ℝ) + ν * x) * x ^ k = μ₁ + ν₁ * x := by
      intro k
      induction k with
      | zero => intro μ ν; exact ⟨μ, ν, fun x _ => by simp⟩
      | succ k ih =>
        intro μ ν
        obtain ⟨μ₁, ν₁, h1⟩ := ih ν (μ + ν * t)
        refine ⟨μ₁, ν₁, fun x hx => ?_⟩
        rw [← h1 x hx]; push_cast
        linear_combination (ν : ℝ) * x ^ k * hx
    have down : ∀ k : ℕ, ∀ μ ν : ℚ, ∃ μ₁ ν₁ : ℚ, ∀ x : ℝ, x ^ 2 = t * x + 1 →
        ((μ : ℝ) + ν * x) * (x ^ k)⁻¹ = μ₁ + ν₁ * x := by
      intro k
      induction k with
      | zero => intro μ ν; exact ⟨μ, ν, fun x _ => by simp⟩
      | succ k ih =>
        intro μ ν
        obtain ⟨μ₁, ν₁, h1⟩ := ih (ν - μ * t) μ
        refine ⟨μ₁, ν₁, fun x hx => ?_⟩
        rw [← h1 x hx]; push_cast
        have hx' := hx0 x hx
        have hxk : x ^ k ≠ 0 := pow_ne_zero k hx'
        rw [pow_succ]
        field_simp
        linear_combination (-(μ : ℝ)) * hx
    intro k μ ν
    rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
    · obtain ⟨μ₁, ν₁, h1⟩ := up j μ ν
      exact ⟨μ₁, ν₁, fun x hx => by rw [zpow_natCast]; exact h1 x hx⟩
    · obtain ⟨μ₁, ν₁, h1⟩ := down j μ ν
      exact ⟨μ₁, ν₁, fun x hx => by rw [zpow_neg, zpow_natCast]; exact h1 x hx⟩
  have hb : b ≠ 0 := by rintro rfl; norm_num at h
  obtain ⟨μ₁, ν₁, h1⟩ := key (3 * n + 3) μ ν
  refine ⟨(t ^ 3 + 2 * t) * μ₁, (t ^ 3 + 2 * t) * ν₁, ?_, ?_⟩
  · have := h1 b h
    push_cast
    linear_combination ((t : ℝ) ^ 3 + 2 * t) * this
  · have := h1 (-1 / b) (ScaleStepCascade.conjugate_step b t hb h)
    push_cast
    linear_combination ((t : ℝ) ^ 3 + 2 * t) * this

/-- ATG.10.C03 (2), the limit downward: with the strength `|sin z / z|` at `z_n = a b'^{3n+3}`,
`a ≠ 0`, `0 < |b'| < 1`, the strength at the steps `n = -k` tends to zero as `k` grows. -/
theorem strength_downward_tendsto_zero {a b' : ℝ} (ha : a ≠ 0) (hb0 : b' ≠ 0) (hb1 : |b'| < 1) :
    Tendsto (fun k : ℕ => |Real.sin (a * b' ^ (3 * (-(k : ℤ)) + 3))
      / (a * b' ^ (3 * (-(k : ℤ)) + 3))|) atTop (𝓝 0) := by
  have hbound := CoverageCompletion.strength_along_cascade.2.2
  have hlim : Tendsto (fun k : ℕ => (|b'| ^ 3) ^ k * (|b'⁻¹| ^ 3 / |a|)) atTop (𝓝 0) := by
    have h3 : |b'| ^ 3 < 1 := pow_lt_one₀ (abs_nonneg _) hb1 (by norm_num)
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h3).mul_const
      (|b'⁻¹| ^ 3 / |a|)
    simpa using this
  refine squeeze_zero (fun k => abs_nonneg _) (fun k => ?_) hlim
  have hz : a * b' ^ (3 * (-(k : ℤ)) + 3) ≠ 0 := mul_ne_zero ha (zpow_ne_zero _ hb0)
  refine (hbound _ hz).trans (le_of_eq ?_)
  have hpow : b' ^ (3 * (-(k : ℤ)) + 3) = ((b' ^ 3) ^ k)⁻¹ * b' ^ 3 := by
    rw [zpow_add₀ hb0, mul_neg, zpow_neg, zpow_mul]
    norm_cast
  rw [hpow, abs_mul, abs_mul, abs_inv, abs_pow, abs_pow, abs_inv]
  have h1 : |b'| ≠ 0 := abs_ne_zero.mpr hb0
  have h2 : |a| ≠ 0 := abs_ne_zero.mpr ha
  field_simp

/-! ## ATG.10.C04: a line at the label zero -/

/-- ATG.10.C04, the inequality with the strength one at the label zero: with the strength
`F = |sinc z|`, `z = π W y'/H`, where `sinc 0 = 1`, two different lines with strengths other than
zero satisfy `1/F₁ + 1/F₂ ≥ (2π² W / H²) N / δ`, `δ = 2π |y₁ - y₂| / H`,
`N = |(y₁ - y₂)(y₁' - y₂')|`; a line at the label zero, with `y = y' = 0` and the strength one, is
included. -/
theorem two_lines_bound_with_label_zero {H W : ℝ} (hH : 0 < H) (hW : 0 < W) (y₁ y₂ y₁' y₂' : ℝ)
    (hy : y₁ ≠ y₂) (hF₁ : Real.sinc (Real.pi * W * y₁' / H) ≠ 0)
    (hF₂ : Real.sinc (Real.pi * W * y₂' / H) ≠ 0) :
    2 * Real.pi ^ 2 * W / H ^ 2 * (|(y₁ - y₂) * (y₁' - y₂')| / (2 * Real.pi * |y₁ - y₂| / H))
      ≤ 1 / |Real.sinc (Real.pi * W * y₁' / H)| + 1 / |Real.sinc (Real.pi * W * y₂' / H)| ∧
    Real.sinc (Real.pi * W * 0 / H) = 1 := by
  have key : ∀ z : ℝ, Real.sinc z ≠ 0 → |z| ≤ 1 / |Real.sinc z| := by
    intro z hz
    by_cases h0 : z = 0
    · subst h0; simp
    · rw [Real.sinc_of_ne_zero h0] at hz ⊢
      rw [abs_div, one_div, inv_div]
      have hs : 0 < |Real.sin z| := abs_pos.mpr (fun h => hz (by rw [h, zero_div]))
      rw [le_div_iff₀ hs]
      calc |z| * |Real.sin z| ≤ |z| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_sin_le_one z) (abs_nonneg z)
        _ = |z| := mul_one _
  refine ⟨?_, by simp⟩
  have hd : 0 < |y₁ - y₂| := abs_pos.mpr (sub_ne_zero.mpr hy)
  have hpi := Real.pi_pos
  have hc : 0 < Real.pi * W / H := by positivity
  have hL : 2 * Real.pi ^ 2 * W / H ^ 2 * (|(y₁ - y₂) * (y₁' - y₂')| / (2 * Real.pi * |y₁ - y₂| / H))
      = Real.pi * W / H * |y₁' - y₂'| := by
    rw [abs_mul]; field_simp
  rw [hL]
  have h1 := key _ hF₁
  have h2 := key _ hF₂
  have e1 : |Real.pi * W * y₁' / H| = Real.pi * W / H * |y₁'| := by
    rw [show Real.pi * W * y₁' / H = Real.pi * W / H * y₁' by ring, abs_mul, abs_of_pos hc]
  have e2 : |Real.pi * W * y₂' / H| = Real.pi * W / H * |y₂'| := by
    rw [show Real.pi * W * y₂' / H = Real.pi * W / H * y₂' by ring, abs_mul, abs_of_pos hc]
  rw [e1] at h1; rw [e2] at h2
  have h3 : |y₁' - y₂'| ≤ |y₁'| + |y₂'| := abs_sub _ _
  nlinarith [mul_le_mul_of_nonneg_left h3 hc.le]

/-! ## ATG.10.C06 (2): every label -/

/-- ATG.10.C06 (2), every label: a step along the prime `p`, which multiplies the label `q` by `p³`,
multiplies the factor `1 / max(1, |q|_p)` of the strength by `p^{min(3, v)}`, `p^v` the power of `p`
in the denominator of `q`; `v = 0` when `p` is not in the denominator, in particular when `p`
divides the numerator, and then the strength does not change. -/
theorem strength_step_every_label (p : ℕ) [hp : Fact p.Prime] (q : ℚ) :
    max 1 (padicNorm p q) / max 1 (padicNorm p ((p : ℚ) ^ 3 * q))
      = (p : ℚ) ^ (min 3 (-padicValRat p q).toNat) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  by_cases hq : q = 0
  · subst hq; simp
  have hnorm : padicNorm p q = (p : ℚ) ^ (-padicValRat p q) := padicNorm.eq_zpow_of_ne_zero hq
  have hmul : padicNorm p ((p : ℚ) ^ 3 * q) = (p : ℚ) ^ (-padicValRat p q - 3) := by
    rw [padicNorm.eq_zpow_of_ne_zero (mul_ne_zero (pow_ne_zero 3 hp0) hq),
      padicValRat.mul (pow_ne_zero 3 hp0) hq, padicValRat.pow,
      padicValRat.self hp.out.one_lt]
    congr 1; push_cast; ring
  rcases le_or_gt 0 (padicValRat p q) with hv | hv
  · have h1 : padicNorm p q ≤ 1 := by
      rw [hnorm]; exact zpow_le_one_of_nonpos₀ hp1.le (by omega)
    have h2 : padicNorm p ((p : ℚ) ^ 3 * q) ≤ 1 := by
      rw [hmul]; exact zpow_le_one_of_nonpos₀ hp1.le (by omega)
    have hz : (-padicValRat p q).toNat = 0 := by omega
    rw [max_eq_left h1, max_eq_left h2, hz]; simp
  · obtain ⟨v, hv'⟩ : ∃ v : ℕ, -padicValRat p q = v := ⟨(-padicValRat p q).toNat, by omega⟩
    have hq' : padicNorm p q = (p : ℚ) ^ v := by rw [hnorm, hv', zpow_natCast]
    have hz : (-padicValRat p q).toNat = v := by omega
    rw [hz]
    by_cases hp2 : p = 2
    · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      exact (CoverageCompletion.strengths_on_lattice_of_steps p 3 (by omega) q).1 v hq'
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact (CoverageCompletion.strengths_on_lattice_of_steps p 2 hp2 q).1 v hq'

/-! ## ATG.12.T02: the rank of rectangular matrices, and its uniqueness -/

section RankRectangular

open Matrix

variable {K : Type*} [Field K]

/-- ATG.12.T02, a step of the proof: two matrices each of which is a restriction of the other, by
matrices on the two sides, have the same rank. -/
theorem rank_eq_of_mutual_restriction {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] {A : Matrix m n K} {A' : Matrix m' n' K} (L : Matrix m' m K) (R : Matrix n n' K)
    (L' : Matrix m m' K) (R' : Matrix n' n K) (h : L * A * R = A') (h' : L' * A' * R' = A) :
    A.rank = A'.rank := by
  apply le_antisymm
  · rw [← h']
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [← h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- A matrix that need not be square, placed as a block of a square matrix. -/
private def squareBlockOf {m n : Type*} (A : Matrix m n K) : Matrix (m ⊕ n) (m ⊕ n) K :=
  Matrix.fromBlocks 0 A 0 0

/-- A matrix and its square block are restrictions of each other. -/
private theorem squareBlockOf_restriction {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n K) :
    (Matrix.fromRows (1 : Matrix m m K) (0 : Matrix n m K)) * A
        * (Matrix.fromCols (0 : Matrix n m K) (1 : Matrix n n K)) = squareBlockOf A ∧
    (Matrix.fromCols (1 : Matrix m m K) (0 : Matrix m n K)) * squareBlockOf A
        * (Matrix.fromRows (0 : Matrix m n K) (1 : Matrix n n K)) = A := by
  constructor
  · rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
    simp [squareBlockOf]
  · rw [squareBlockOf, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    simp

/-- The square block has the rank of the matrix. -/
private theorem rank_squareBlockOf {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n K) : (squareBlockOf A).rank = A.rank :=
  (rank_eq_of_mutual_restriction _ _ _ _ (squareBlockOf_restriction A).1 (squareBlockOf_restriction A).2).symm

/-- ATG.12.T02: the rank adds on block sums, for matrices of any shape over a field (sites of
different dimension). -/
theorem rank_block_sum_rectangular {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] [DecidableEq m] [DecidableEq n] [DecidableEq m'] [DecidableEq n']
    (A : Matrix m n K) (B : Matrix m' n' K) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  obtain ⟨a1, a2⟩ := squareBlockOf_restriction A
  obtain ⟨b1, b2⟩ := squareBlockOf_restriction B
  rw [← rank_squareBlockOf A, ← rank_squareBlockOf B, ← CoverageCompletion.rank_block_sum]
  refine rank_eq_of_mutual_restriction
    (Matrix.fromBlocks (Matrix.fromRows (1 : Matrix m m K) (0 : Matrix n m K)) 0 0
      (Matrix.fromRows (1 : Matrix m' m' K) (0 : Matrix n' m' K)))
    (Matrix.fromBlocks (Matrix.fromCols (0 : Matrix n m K) (1 : Matrix n n K)) 0 0
      (Matrix.fromCols (0 : Matrix n' m' K) (1 : Matrix n' n' K)))
    (Matrix.fromBlocks (Matrix.fromCols (1 : Matrix m m K) (0 : Matrix m n K)) 0 0
      (Matrix.fromCols (1 : Matrix m' m' K) (0 : Matrix m' n' K)))
    (Matrix.fromBlocks (Matrix.fromRows (0 : Matrix m n K) (1 : Matrix n n K)) 0 0
      (Matrix.fromRows (0 : Matrix m' n' K) (1 : Matrix n' n' K))) ?_ ?_
  · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [a1, b1]
  · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [a2, b2]

/-- ATG.12.T02: the rank multiplies under the product of Kronecker, for matrices of any shape over a
field (sites of different dimension). -/
theorem rank_kronecker_product_rectangular {m n m' n' : Type*} [Fintype m] [Fintype n] [Fintype m']
    [Fintype n'] [DecidableEq m] [DecidableEq n] [DecidableEq m'] [DecidableEq n']
    (A : Matrix m n K) (B : Matrix m' n' K) :
    (Matrix.kroneckerMap (· * ·) A B).rank = A.rank * B.rank := by
  obtain ⟨a1, a2⟩ := squareBlockOf_restriction A
  obtain ⟨b1, b2⟩ := squareBlockOf_restriction B
  rw [← rank_squareBlockOf A, ← rank_squareBlockOf B, ← CoverageCompletion.rank_kronecker_product]
  refine rank_eq_of_mutual_restriction
    (Matrix.kroneckerMap (· * ·) (Matrix.fromRows (1 : Matrix m m K) (0 : Matrix n m K))
      (Matrix.fromRows (1 : Matrix m' m' K) (0 : Matrix n' m' K)))
    (Matrix.kroneckerMap (· * ·) (Matrix.fromCols (0 : Matrix n m K) (1 : Matrix n n K))
      (Matrix.fromCols (0 : Matrix n' m' K) (1 : Matrix n' n' K)))
    (Matrix.kroneckerMap (· * ·) (Matrix.fromCols (1 : Matrix m m K) (0 : Matrix m n K))
      (Matrix.fromCols (1 : Matrix m' m' K) (0 : Matrix m' n' K)))
    (Matrix.kroneckerMap (· * ·) (Matrix.fromRows (0 : Matrix m n K) (1 : Matrix n n K))
      (Matrix.fromRows (0 : Matrix m' n' K) (1 : Matrix n' n' K))) ?_ ?_
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, a1, b1]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, a2, b2]

/-- A square matrix of the rank `r` and the identity block of the size `r` are restrictions of each
other. -/
private theorem square_identity_restriction {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k K) (r : ℕ) (hr : r = M.rank) :
    ∃ (L : Matrix (Fin r) k K) (R : Matrix k (Fin r) K) (L' : Matrix k (Fin r) K)
      (R' : Matrix (Fin r) k K), L * M * R = 1 ∧ L' * R' = M := by
  subst hr
  obtain ⟨V, U, e, hV, hU, hN⟩ := Matrix.exists_rank_normal_form M
  have hVd : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hUd : IsUnit U.det := (Matrix.isUnit_iff_isUnit_det U).mp hU
  set C : Matrix k (Fin M.rank) K :=
    (Matrix.fromRows (1 : Matrix (Fin M.rank) (Fin M.rank) K)
      (0 : Matrix (Fin (Fintype.card k - M.rank)) (Fin M.rank) K)).submatrix e (Equiv.refl _)
    with hC
  set D : Matrix (Fin M.rank) k K :=
    (Matrix.fromCols (1 : Matrix (Fin M.rank) (Fin M.rank) K)
      (0 : Matrix (Fin M.rank) (Fin (Fintype.card k - M.rank)) K)).submatrix (Equiv.refl _) e
    with hD
  have hCD : C * D = V * M * U := by
    rw [hN, hC, hD, Matrix.submatrix_mul_equiv, Matrix.fromRows_mul_fromCols]
    simp
  have hDC : D * C = 1 := by
    rw [hC, hD, Matrix.submatrix_mul_equiv, Matrix.fromCols_mul_fromRows]
    simp
  refine ⟨D * V, U * C, V⁻¹ * C, D * U⁻¹, ?_, ?_⟩
  · calc D * V * M * (U * C) = D * (V * M * U) * C := by simp only [Matrix.mul_assoc]
      _ = (D * C) * (D * C) := by rw [← hCD]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDC, Matrix.mul_one]
  · calc V⁻¹ * C * (D * U⁻¹) = V⁻¹ * (C * D) * U⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (V⁻¹ * V) * M * (U * U⁻¹) := by rw [hCD]; simp only [Matrix.mul_assoc]
      _ = M := by
        rw [Matrix.nonsing_inv_mul V hVd, Matrix.mul_nonsing_inv U hUd, Matrix.one_mul,
          Matrix.mul_one]

/-- ATG.12.T02, the normal form for any shape: a matrix of the rank `r` and the identity block of
the size `r` are restrictions of each other. -/
theorem mutual_restriction_with_identity {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n K) :
    ∃ (L : Matrix (Fin A.rank) m K) (R : Matrix n (Fin A.rank) K) (L' : Matrix m (Fin A.rank) K)
      (R' : Matrix (Fin A.rank) n K),
      L * A * R = 1 ∧ L' * (1 : Matrix (Fin A.rank) (Fin A.rank) K) * R' = A := by
  obtain ⟨a1, a2⟩ := squareBlockOf_restriction A
  obtain ⟨L, R, L', R', h1, h2⟩ := square_identity_restriction (squareBlockOf A) A.rank (rank_squareBlockOf A).symm
  refine ⟨(L * Matrix.fromRows (1 : Matrix m m K) (0 : Matrix n m K) : Matrix (Fin A.rank) m K),
    (Matrix.fromCols (0 : Matrix n m K) (1 : Matrix n n K) * R : Matrix n (Fin A.rank) K),
    (Matrix.fromCols (1 : Matrix m m K) (0 : Matrix m n K) * L' : Matrix m (Fin A.rank) K),
    (R' * Matrix.fromRows (0 : Matrix m n K) (1 : Matrix n n K) : Matrix (Fin A.rank) n K), ?_, ?_⟩
  · rw [← h1, ← a1]; simp only [Matrix.mul_assoc]
  · rw [Matrix.mul_one]
    conv_rhs => rw [← a2, ← h2]
    simp only [Matrix.mul_assoc]

/-- ATG.12.T02, the uniqueness: let `φ` give a real number to every matrix over a field, of any
numbers of rows and columns, so that it vanishes on the zero matrices, is one on the unit of size
one, adds on block sums and does not increase under restriction by matrices on the two sides. Then
`φ` is the rank. (That an evaluation is not negative and multiplies on products is not needed.) -/
theorem rank_only_evaluation (φ : ∀ m n : ℕ, Matrix (Fin m) (Fin n) K → ℝ)
    (h0 : ∀ m n, φ m n 0 = 0) (h1 : φ 1 1 1 = 1)
    (hadd : ∀ (m n m' n' : ℕ) (A : Matrix (Fin m) (Fin n) K) (B : Matrix (Fin m') (Fin n') K),
      φ (m + m') (n + n') (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B))
        = φ m n A + φ m' n' B)
    (hres : ∀ (m n m' n' : ℕ) (L : Matrix (Fin m') (Fin m) K) (A : Matrix (Fin m) (Fin n) K)
      (R : Matrix (Fin n) (Fin n') K), φ m' n' (L * A * R) ≤ φ m n A)
    (m n : ℕ) (A : Matrix (Fin m) (Fin n) K) : φ m n A = A.rank := by
  have hid : ∀ r : ℕ, φ r r 1 = r := by
    intro r
    induction r with
    | zero =>
      have : (1 : Matrix (Fin 0) (Fin 0) K) = 0 := Subsingleton.elim _ _
      rw [this, h0]; simp
    | succ r ih =>
      have h := hadd r r 1 1 1 1
      rw [Matrix.fromBlocks_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv, ih, h1] at h
      rw [h]; push_cast; ring
  obtain ⟨L, R, L', R', e1, e2⟩ := mutual_restriction_with_identity A
  apply le_antisymm
  · have := hres _ _ _ _ L' (1 : Matrix (Fin A.rank) (Fin A.rank) K) R'
    rw [e2, hid] at this
    exact this
  · have := hres _ _ _ _ L A R
    rw [e1, hid] at this
    exact this

end RankRectangular

/-! ## ATG.01.T04, ATG.12.T01, ATG.16.C01: coefficients and the tensor space -/

section TensorSpace

open TensorProduct PiTensorProduct Module

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {ι κ : σ → Type*} [∀ x, Fintype (ι x)]
  [∀ x, Fintype (κ x)] [∀ x, DecidableEq (ι x)] {k : Type*} [CommRing k]
  {V W : σ → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module k (V x)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module k (W x)]

omit [DecidableEq σ] [∀ x, Fintype (ι x)] [∀ x, DecidableEq (ι x)] in
/-- ATG.01.T04, ATG.16.C01: with a basis at every site, the coefficients of the `n`-th tensor power
of a tensor `T` of the tensor space `⨂ₓ Vₓ`, in the product basis of the `n`-fold tensor product of
that space, are the products `tensorPow` of the coefficients of `T`, one multi-index for each copy.
(The power is taken as the tensor of the `n` copies; its regrouping by sites is the bijection
`regroup` of the indices.) -/
theorem coefficients_of_tensor_power (b : ∀ x, Basis (ι x) k (V x)) (T : ⨂[k] x, V x) (n : ℕ)
    (j : Fin n → ∀ x, ι x) :
    (Basis.piTensorProduct (fun _ : Fin n => Basis.piTensorProduct b)).repr
        (⨂ₜ[k] _ : Fin n, T) j
      = tensorPow (fun i => (Basis.piTensorProduct b).repr T i) n j := by
  rw [Basis.piTensorProduct_repr_tprod_apply]
  rfl

/-- ATG.12.T01, ATG.12.D01: with bases at the sites, the coefficients of the restriction
`(⨂ₓ fₓ) T` of a tensor of the tensor space by local linear maps are given by `restrict`, with the
matrices of the local maps, from the coefficients of `T`. So the statements made for coefficients
and matrices are statements on the tensor space with its local maps. -/
theorem coefficients_of_restriction (b : ∀ x, Basis (ι x) k (V x)) (b' : ∀ x, Basis (κ x) k (W x))
    (F : ∀ x, V x →ₗ[k] W x) (T : ⨂[k] x, V x) (i' : ∀ x, κ x) :
    (Basis.piTensorProduct b').repr (PiTensorProduct.map F T) i'
      = restrict (fun x => LinearMap.toMatrix (b x) (b' x) (F x))
          (fun i => (Basis.piTensorProduct b).repr T i) i' := by
  have hT : T = ∑ i, (Basis.piTensorProduct b).repr T i • Basis.piTensorProduct b i :=
    ((Basis.piTensorProduct b).sum_repr T).symm
  conv_lhs => rw [hT]
  simp only [map_sum, map_smul, Basis.piTensorProduct_apply, PiTensorProduct.map_tprod, restrict,
    LinearMap.toMatrix_apply]
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.smul_apply, Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul, mul_comm]

end TensorSpace

/-! ## ATG.15.T01: the uniform margin for (D) -/

/-- ATG.15.T01, the consequence for (D): write (D) divided by the main fraction as
`d ≤ (p_L K_L + p_G K_G + c h(p)) / p_Z`, with `K_L, K_G ≥ 0`, `h` the entropy in natural logarithms
and `c ≥ 0` (the half-perimeter divided by `log 2`). The right side does not decrease in either
fraction; and if (D) fails strictly at `(α, β)`, `α ≥ 0`, `α + β < 1`, it fails by one margin
`ε > 0` for all fractions `0 ≤ p_L ≤ ℓ`, `0 ≤ p_G ≤ u`, for some `ℓ > α`, `u > β`. -/
theorem margin_for_D {KL KG c α β d : ℝ} (hKL : 0 ≤ KL) (hKG : 0 ≤ KG) (hc : 0 ≤ c) (hα : 0 ≤ α)
    (hαβ : α + β < 1)
    (hfail : (α * KL + β * KG
      + c * (Real.negMulLog α + Real.negMulLog β + Real.negMulLog (1 - α - β))) / (1 - α - β) < d) :
    ∃ ℓ u ε : ℝ, α < ℓ ∧ β < u ∧ ℓ + u < 1 ∧ 0 < ε ∧ ∀ x y : ℝ, 0 ≤ x → x ≤ ℓ → 0 ≤ y → y ≤ u →
      (x * KL + y * KG
        + c * (Real.negMulLog x + Real.negMulLog y + Real.negMulLog (1 - x - y))) / (1 - x - y) + ε
        ≤ d := by
  set F : ℝ → ℝ → ℝ := fun x y => (x * KL + y * KG
    + c * (Real.negMulLog x + Real.negMulLog y + Real.negMulLog (1 - x - y))) / (1 - x - y) with hF
  -- monotone in the first fraction
  have mono1 : ∀ x x' y : ℝ, 0 ≤ x → x ≤ x' → 0 ≤ y → x' + y < 1 → F x y ≤ F x' y := by
    intro x x' y hx hxx' hy h1
    have hm := (CoverageCompletion.entropy_ratio_monotone y hy).1
      ⟨hx, by linarith⟩ ⟨hx.trans hxx', by linarith⟩ hxx'
    simp only at hm
    have hp : 0 < 1 - x' - y := by linarith
    have hp' : 0 < 1 - x - y := by linarith
    have e : ∀ t : ℝ, F t y = t * KL / (1 - t - y) + y * KG / (1 - t - y)
        + c * ((Real.negMulLog t + Real.negMulLog y + Real.negMulLog (1 - t - y)) / (1 - t - y)) := by
      intro t; simp only [hF]; ring
    rw [e, e]
    have t1 : x * KL / (1 - x - y) ≤ x' * KL / (1 - x' - y) :=
      div_le_div₀ (mul_nonneg (hx.trans hxx') hKL) (mul_le_mul_of_nonneg_right hxx' hKL) hp
        (by linarith)
    have t2 : y * KG / (1 - x - y) ≤ y * KG / (1 - x' - y) :=
      div_le_div_of_nonneg_left (mul_nonneg hy hKG) hp (by linarith)
    have t3 := mul_le_mul_of_nonneg_left hm hc
    linarith
  -- monotone in the second fraction
  have mono2 : ∀ x y y' : ℝ, 0 ≤ x → 0 ≤ y → y ≤ y' → x + y' < 1 → F x y ≤ F x y' := by
    intro x y y' hx hy hyy' h1
    have hm := (CoverageCompletion.entropy_ratio_monotone x hx).2
      ⟨hy, by linarith⟩ ⟨hy.trans hyy', by linarith⟩ hyy'
    simp only at hm
    have hp : 0 < 1 - x - y' := by linarith
    have hp' : 0 < 1 - x - y := by linarith
    have e : ∀ t : ℝ, F x t = x * KL / (1 - x - t) + t * KG / (1 - x - t)
        + c * ((Real.negMulLog x + Real.negMulLog t + Real.negMulLog (1 - x - t)) / (1 - x - t)) := by
      intro t; simp only [hF]; ring
    rw [e, e]
    have t1 : x * KL / (1 - x - y) ≤ x * KL / (1 - x - y') :=
      div_le_div_of_nonneg_left (mul_nonneg hx hKL) hp (by linarith)
    have t2 : y * KG / (1 - x - y) ≤ y' * KG / (1 - x - y') :=
      div_le_div₀ (mul_nonneg (hy.trans hyy') hKG) (mul_le_mul_of_nonneg_right hyy' hKG) hp
        (by linarith)
    have t3 := mul_le_mul_of_nonneg_left hm hc
    linarith
  -- continuity along the diagonal
  have hnum : Continuous fun s : ℝ => (α + s) * KL + (β + s) * KG
      + c * (Real.negMulLog (α + s) + Real.negMulLog (β + s)
        + Real.negMulLog (1 - (α + s) - (β + s))) := by
    have hn := Real.continuous_negMulLog
    have e1 : Continuous fun s : ℝ => Real.negMulLog (α + s) := hn.comp (by fun_prop)
    have e2 : Continuous fun s : ℝ => Real.negMulLog (β + s) := hn.comp (by fun_prop)
    have e3 : Continuous fun s : ℝ => Real.negMulLog (1 - (α + s) - (β + s)) :=
      hn.comp (by fun_prop)
    fun_prop
  have hden : Continuous fun s : ℝ => 1 - (α + s) - (β + s) := by fun_prop
  have hden0 : (1 : ℝ) - (α + 0) - (β + 0) ≠ 0 := by
    rw [add_zero, add_zero]; exact ne_of_gt (by linarith)
  have hcont : ContinuousAt (fun s : ℝ => F (α + s) (β + s)) 0 :=
    hnum.continuousAt.div hden.continuousAt hden0
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), F (α + s) (β + s) < d := by
    have h0 : F (α + 0) (β + 0) < d := by simpa [hF] using hfail
    exact hcont.eventually (gt_mem_nhds h0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set s := min (δ / 2) ((1 - α - β) / 4) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by linarith)
  have hs1 : s ≤ δ / 2 := min_le_left _ _
  have hs2 : s ≤ (1 - α - β) / 4 := min_le_right _ _
  have hlt : F (α + s) (β + s) < d := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hs0]; linarith)
  refine ⟨α + s, β + s, d - F (α + s) (β + s), by linarith, by linarith, by linarith, by linarith,
    fun x y hx hxl hy hyu => ?_⟩
  have h1 : F x y ≤ F (α + s) y := mono1 x (α + s) y hx hxl hy (by linarith)
  have h2 : F (α + s) y ≤ F (α + s) (β + s) := mono2 (α + s) y (β + s) (by linarith) hy hyu
    (by linarith)
  have : F x y + (d - F (α + s) (β + s)) ≤ d := by linarith
  exact this

/-! ## ATG.10.T06 (3): the reading summed round the ring -/

/-- ATG.10.T06 (3): the product of a part of the comb at the label (order, mode number)
`(g a₁, n₀ + g a₁ + k a₁')` with the conjugate of the part at `(g a₂, n₀ + g a₂ + k a₂')` has the
order `g (a₁ - a₂)`, a multiple of `g`, and depends on the place `φ` round the ring by the factor
`e^{i n φ}`, `n` the difference of the mode numbers. If its sum round the ring is not zero, the order
is a multiple of the least common multiple of `g` and `k`. -/
theorem comb_reading_summed_round_ring (g k n₀ a₁ a₁' a₂ a₂' : ℤ)
    (h : ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I
      * (((n₀ + g * a₁ + k * a₁') - (n₀ + g * a₂ + k * a₂') : ℤ) : ℂ) * φ) ≠ 0) :
    g ∣ g * a₁ - g * a₂ ∧ (Int.lcm g k : ℤ) ∣ g * a₁ - g * a₂ := by
  refine ⟨⟨a₁ - a₂, by ring⟩, ?_⟩
  set n : ℤ := (n₀ + g * a₁ + k * a₁') - (n₀ + g * a₂ + k * a₂') with hn
  have hn0 : n = 0 := by
    by_contra hne
    apply h
    have hc : Complex.I * (n : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hne)
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = n * (2 * Real.pi * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I n
    rw [this]; simp
  have hk : k ∣ g * a₁ - g * a₂ := ⟨a₂' - a₁', by linarith⟩
  exact (LightInMaterials.comb_total_rate g k _).mp ⟨⟨a₁ - a₂, by ring⟩, hk⟩

/-! ## ATG.03.C06 (2): the reduced states and the entropy of the two channels together -/

/-- The state of the two-channel model at the angle `θ`, by its coefficients on the occupations of
the channels `A` and `B`: `cos θ` on `|10⟩` and `-i sin θ` on `|01⟩`. -/
noncomputable def twoChannelState (θ : ℝ) : Fin 2 → Fin 2 → ℂ :=
  fun i j => if i = 1 ∧ j = 0 then (Real.cos θ : ℂ)
    else if i = 0 ∧ j = 1 then -Complex.I * (Real.sin θ : ℂ) else 0

/-- ATG.03.C06: the four coefficients of the state of the two-channel model. -/
theorem twoChannelState_values (θ : ℝ) :
    twoChannelState θ 0 0 = 0 ∧ twoChannelState θ 0 1 = -Complex.I * (Real.sin θ : ℂ) ∧
    twoChannelState θ 1 0 = (Real.cos θ : ℂ) ∧ twoChannelState θ 1 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [twoChannelState]

/-- ATG.03.C06 (2), the reduced states: the reduced state of the channel `A`,
`ρ_A(i, i') = ∑_j ψ(i, j) conj ψ(i', j)`, is diagonal with the weights `1 - p`, `p` on the
occupations `0`, `1`, `p = cos² θ`, and that of `B` is diagonal with the weights `p`, `1 - p`. So
both have the entropy `-p log p - (1 - p) log (1 - p)`, the sum of `-w log w` over these weights. -/
theorem two_channel_reduced_states (θ : ℝ) :
    (Matrix.of fun i i' : Fin 2 => ∑ j, twoChannelState θ i j * star (twoChannelState θ i' j))
      = Matrix.diagonal ![((Real.sin θ ^ 2 : ℝ) : ℂ), ((Real.cos θ ^ 2 : ℝ) : ℂ)] ∧
    (Matrix.of fun j j' : Fin 2 => ∑ i, twoChannelState θ i j * star (twoChannelState θ i j'))
      = Matrix.diagonal ![((Real.cos θ ^ 2 : ℝ) : ℂ), ((Real.sin θ ^ 2 : ℝ) : ℂ)] ∧
    Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 ∧
    Real.negMulLog (Real.sin θ ^ 2) + Real.negMulLog (Real.cos θ ^ 2)
      = -(Real.cos θ ^ 2 * Real.log (Real.cos θ ^ 2))
        - (1 - Real.cos θ ^ 2) * Real.log (1 - Real.cos θ ^ 2) := by
  have hsc := Real.sin_sq_add_cos_sq θ
  obtain ⟨h00, h01, h10, h11⟩ := twoChannelState_values θ
  have hconj : (starRingEnd ℂ) (-Complex.I * (Real.sin θ : ℂ)) = Complex.I * (Real.sin θ : ℂ) := by
    rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  refine ⟨?_, ?_, by linarith, ?_⟩
  · ext i i'
    fin_cases i <;> fin_cases i' <;>
      simp only [Matrix.of_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11,
        Matrix.diagonal_apply, Complex.star_def, hconj, Complex.conj_ofReal, map_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> push_cast <;>
      first
        | linear_combination (-(Real.sin θ : ℂ) ^ 2) * Complex.I_sq
        | linear_combination (-(Complex.sin (θ : ℂ)) ^ 2) * Complex.I_sq
        | ring
  · ext j j'
    fin_cases j <;> fin_cases j' <;>
      simp only [Matrix.of_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11,
        Matrix.diagonal_apply, Complex.star_def, hconj, Complex.conj_ofReal, map_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] <;> push_cast <;>
      first
        | linear_combination (-(Real.sin θ : ℂ) ^ 2) * Complex.I_sq
        | linear_combination (-(Complex.sin (θ : ℂ)) ^ 2) * Complex.I_sq
        | ring
  · have : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith
    rw [this]; simp only [Real.negMulLog]; ring

/-- ATG.03.C06 (2), `S_AB = 0`: the state `ρ = ψ ψ†` of the two channels together has the trace one
and is its own square; so each of its eigenvalues is `0` or `1`, and `-w log w` vanishes on each:
the entropy of the two channels together is zero. -/
theorem two_channel_joint_state_pure (θ : ℝ) :
    (∑ p : Fin 2 × Fin 2, twoChannelState θ p.1 p.2 * star (twoChannelState θ p.1 p.2) = 1) ∧
    (Matrix.of fun p q : Fin 2 × Fin 2 =>
        twoChannelState θ p.1 p.2 * star (twoChannelState θ q.1 q.2))
      * (Matrix.of fun p q : Fin 2 × Fin 2 =>
        twoChannelState θ p.1 p.2 * star (twoChannelState θ q.1 q.2))
      = (Matrix.of fun p q : Fin 2 × Fin 2 =>
        twoChannelState θ p.1 p.2 * star (twoChannelState θ q.1 q.2)) ∧
    (∀ (w : ℝ) (v : Fin 2 × Fin 2 → ℂ), v ≠ 0 →
      (Matrix.of fun p q : Fin 2 × Fin 2 =>
        twoChannelState θ p.1 p.2 * star (twoChannelState θ q.1 q.2)).mulVec v = (w : ℂ) • v →
      (w = 0 ∨ w = 1) ∧ Real.negMulLog w = 0) := by
  have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hnorm : ∑ p : Fin 2 × Fin 2, twoChannelState θ p.1 p.2 * star (twoChannelState θ p.1 p.2)
      = 1 := by
    obtain ⟨h00, h01, h10, h11⟩ := twoChannelState_values θ
    have hconj : (starRingEnd ℂ) (-Complex.I * (Real.sin θ : ℂ)) = Complex.I * (Real.sin θ : ℂ) := by
      rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, h00, h01, h10, h11, Complex.star_def, hconj, Complex.conj_ofReal,
      map_zero, Fin.isValue]
    linear_combination (-(Real.sin θ : ℂ) ^ 2) * Complex.I_sq + hsc
  have hsq : (Matrix.of fun p q : Fin 2 × Fin 2 =>
        twoChannelState θ p.1 p.2 * star (twoChannelState θ q.1 q.2))
      * (Matrix.of fun p q : Fin 2 × Fin 2 =>
        twoChannelState θ p.1 p.2 * star (twoChannelState θ q.1 q.2))
      = (Matrix.of fun p q : Fin 2 × Fin 2 =>
        twoChannelState θ p.1 p.2 * star (twoChannelState θ q.1 q.2)) := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.of_apply]
    have : ∀ x : Fin 2 × Fin 2, twoChannelState θ p.1 p.2 * star (twoChannelState θ x.1 x.2)
          * (twoChannelState θ x.1 x.2 * star (twoChannelState θ q.1 q.2))
        = (twoChannelState θ p.1 p.2 * star (twoChannelState θ q.1 q.2))
          * (twoChannelState θ x.1 x.2 * star (twoChannelState θ x.1 x.2)) := fun x => by ring
    simp only [this]
    rw [← Finset.mul_sum, hnorm, mul_one]
  refine ⟨hnorm, hsq, fun w v hv hw => ?_⟩
  have h2 := congrArg (fun M => Matrix.mulVec M v) hsq
  simp only [← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul, smul_smul] at h2
  have h3 : ((w : ℂ) * w - w) • v = 0 := by rw [sub_smul, h2]; simp
  rcases smul_eq_zero.mp h3 with h4 | h4
  · have h5 : w * w - w = 0 := by exact_mod_cast h4
    have h6 : w = 0 ∨ w = 1 := by
      have : w * (w - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · left; exact h
      · right; linarith
    refine ⟨h6, ?_⟩
    rcases h6 with rfl | rfl <;> simp
  · exact absurd h4 hv

/-! ## ATG.09.T04 (5): a sum with weights that are not negative is convex -/

/-- ATG.09.T04 (5): a sum over blocks with weights that are not negative (an integral for a
measure `μ` on the parameters `ρ` of the blocks) of terms each convex in the distance on a convex
set `s` is convex on `s`. -/
theorem sum_over_blocks_convex {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (f : Ω → ℝ → ℝ) (s : Set ℝ) (hs : Convex ℝ s) (hf : ∀ ρ, ConvexOn ℝ s (f ρ))
    (hint : ∀ r ∈ s, MeasureTheory.Integrable (fun ρ => f ρ r) μ) :
    ConvexOn ℝ s fun r => ∫ ρ, f ρ r ∂μ := by
  refine ⟨hs, fun x hx y hy a b ha hb hab => ?_⟩
  have h1 : ∫ ρ, f ρ (a • x + b • y) ∂μ ≤ ∫ ρ, (a * f ρ x + b * f ρ y) ∂μ :=
    MeasureTheory.integral_mono (hint _ (hs hx hy ha hb hab))
      (((hint x hx).const_mul a).add ((hint y hy).const_mul b))
      (fun ρ => by simpa using (hf ρ).2 hx hy ha hb hab)
  rw [MeasureTheory.integral_add ((hint x hx).const_mul a) ((hint y hy).const_mul b),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h1
  simpa using h1

/-- ATG.09.T04 (5): the law for two carriers at opposite scales of the even kind, `tanh r / r` up to
constants, is on no interval that contains `1/10` and `7/5` a sum over blocks, with weights that
are not negative, of terms convex in the distance. -/
theorem opposite_law_no_sum_over_blocks {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (f : Ω → ℝ → ℝ) (s : Set ℝ) (hs : Convex ℝ s)
    (h1 : (1 / 10 : ℝ) ∈ s) (h2 : (7 / 5 : ℝ) ∈ s) (hf : ∀ ρ, ConvexOn ℝ s (f ρ))
    (hint : ∀ r ∈ s, MeasureTheory.Integrable (fun ρ => f ρ r) μ) :
    ¬ ∀ r ∈ s, Real.tanh r / r = ∫ ρ, f ρ r ∂μ := by
  intro h
  have hc := sum_over_blocks_convex μ f s hs hf hint
  have hmid := hc.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : (1 / 2 : ℝ) • (1 / 10 : ℝ) + (1 / 2 : ℝ) • (7 / 5 : ℝ) = 3 / 4 := by norm_num
  have h34 : (3 / 4 : ℝ) ∈ s := e ▸ hs h1 h2 (by norm_num) (by norm_num) (by norm_num)
  simp only [e] at hmid
  rw [← h _ h34, ← h _ h1, ← h _ h2] at hmid
  have := ScaleKernels.opposite_not_convex
  simp only [smul_eq_mul] at hmid
  linarith

/-! ## ATG.10.T06 (1): a lattice of finite index has a basis -/

section LatticeBasis

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- ATG.10.T06 (1): a lattice `Λ` of labels of finite index in `ℤ^r` is generated by the rows of an
integer matrix with a determinant other than zero. So the count of the windings, formal for such a
matrix, holds for every lattice of finite index: the classes of the turns that leave `Λ` in place,
modulo whole turns, are as many as the index of `Λ`. -/
theorem finite_index_lattice_has_basis (Λ : AddSubgroup (ι → ℤ)) (hΛ : Λ.index ≠ 0) :
    ∃ C : Matrix ι ι ℤ, C.det ≠ 0 ∧ AddSubgroup.closure (Set.range C) = Λ ∧
      (∀ θ : ι → ℝ, (∀ m ∈ Λ, ManyLabels.Fixes θ m) ↔ θ ∈ CoverageCompletion.returnsOfRows C 1) ∧
      (CoverageCompletion.wholeMultiples ι 1).relIndex (CoverageCompletion.returnsOfRows C 1)
        = Λ.index := by
  obtain ⟨e⟩ := Int.addSubgroup_index_ne_zero_iff.mp hΛ
  set bN : Module.Basis ι ℤ Λ := (Pi.basisFun ℤ ι).map e.symm.toIntLinearEquiv with hbN
  set C : Matrix ι ι ℤ := Matrix.of fun i => (bN i : ι → ℤ) with hC
  have hcl : AddSubgroup.closure (Set.range C) = Λ := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact (bN i).2
    · intro x hx
      have hsum := bN.sum_repr ⟨x, hx⟩
      have hx' : x = ∑ i, bN.repr ⟨x, hx⟩ i • (bN i : ι → ℤ) := by
        have h := congrArg (fun y : Λ => (y : ι → ℤ)) hsum
        push_cast at h
        exact h.symm
      rw [hx']
      exact sum_mem fun i _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self i)) _
  have hidx := AddSubgroup.index_eq_natAbs_det (Pi.basisFun ℤ ι) Λ bN
  have hdet : C.det ≠ 0 := by
    intro h0
    apply hΛ
    have hT : (Pi.basisFun ℤ ι).toMatrix (fun i => (bN i : ι → ℤ)) = C.transpose := by
      ext i j
      simp [Module.Basis.toMatrix_apply, hC]
    rw [hidx, Module.Basis.det_apply, hT, Matrix.det_transpose, h0]; rfl
  obtain ⟨w1, w2, -⟩ := CoverageCompletion.windings_count C hdet
  refine ⟨C, hdet, hcl, ?_, ?_⟩
  · intro θ; rw [← hcl]; exact w1 θ
  · rw [w2, hcl]

end LatticeBasis

/-! ## ATG.10.C06 (4): rates as close as wished, strengths not -/

/-- ATG.10.C06 (4): with steps along the primes two and three the rates come arbitrarily close
without meeting: for every `ε > 0` and every bound `N ≥ 1` there are numbers of steps `u` and
`v ≥ N` with `2^u ≠ 3^v` and `|2^u 3^{-v} - 1| < ε`. For the label `q 2^{3u} 3^{-3v}` of the
conversion at the rate `w 2^u 3^{-v}` the size at three is `27^v` times that of `q`; so the factor
`1 / max(1, |·|₃)` of the strength is at most `1 / (|q|₃ 27^v)`, as small as wished, while the rate
is as close to `w` as wished: the strength is not continuous in the rate. -/
theorem rates_close_strengths_not (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 0 < N) :
    ∃ u v : ℕ, N ≤ v ∧ (2 : ℝ) ^ u ≠ 3 ^ v ∧ |(2 : ℝ) ^ u / 3 ^ v - 1| < ε ∧
      ∀ q : ℚ, q ≠ 0 →
        padicNorm 3 (q * 2 ^ (3 * u) / 3 ^ (3 * v)) = padicNorm 3 q * 27 ^ v ∧
        1 / max 1 (padicNorm 3 (q * 2 ^ (3 * u) / 3 ^ (3 * v))) ≤ 1 / (padicNorm 3 q * 27 ^ v) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set ξ : ℝ := Real.log 3 / Real.log 2 with hξ
  have hξ0 : 0 < ξ := div_pos hl3 hl2
  -- a denominator `n` large enough
  obtain ⟨n, hn⟩ := exists_nat_gt ((N : ℝ) * Real.log 2 * (1 + 2 / ε))
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    exact_mod_cast this
  obtain ⟨k, hk0, -, hk⟩ := Real.exists_nat_abs_mul_sub_round_le ξ hn0
  have hr0 : 0 ≤ round ((k : ℝ) * ξ) := by
    rw [round_eq]; exact Int.floor_nonneg.mpr (by positivity)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hr0
  rw [hr] at hk
  refine ⟨N * r, N * k, Nat.le_mul_of_pos_right N hk0, ?_, ?_, ?_⟩
  · intro h
    have h' : 2 ^ (N * r) = 3 ^ (N * k) := by exact_mod_cast h
    have hv : 0 < N * k := Nat.mul_pos hN hk0
    rcases Nat.eq_zero_or_pos (N * r) with h0 | h0
    · rw [h0, pow_zero] at h'
      have : 1 < 3 ^ (N * k) := Nat.one_lt_pow hv.ne' (by norm_num)
      omega
    · have h2 : 2 ∣ 3 ^ (N * k) := h' ▸ dvd_pow_self 2 h0.ne'
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
      omega
  · -- the logarithm of the ratio
    set t : ℝ := -(Real.log 2 * (N * ((k : ℝ) * ξ - r))) with ht
    have hexp : (2 : ℝ) ^ (N * r) / 3 ^ (N * k) = Real.exp t := by
      have e2 : (2 : ℝ) ^ (N * r) = Real.exp ((N * r : ℕ) * Real.log 2) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      have e3 : (3 : ℝ) ^ (N * k) = Real.exp ((N * k : ℕ) * Real.log 3) := by
        rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3), ← Real.exp_natCast_mul,
          Real.exp_log (by norm_num : (0 : ℝ) < 3)]
      rw [e2, e3, ← Real.exp_sub]
      congr 1
      rw [ht, hξ]; push_cast; field_simp; ring
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hεfrac : 0 < 1 + 2 / ε := by positivity
    have ht_abs : |t| ≤ N * Real.log 2 / (n + 1) := by
      rw [ht, abs_neg, abs_mul, abs_mul, abs_of_pos hl2, abs_of_nonneg (Nat.cast_nonneg N)]
      have hk' : |(k : ℝ) * ξ - ((r : ℤ) : ℝ)| ≤ 1 / ((n : ℝ) + 1) := hk
      rw [Int.cast_natCast] at hk'
      calc Real.log 2 * (N * |(k : ℝ) * ξ - r|) ≤ Real.log 2 * (N * (1 / ((n : ℝ) + 1))) := by
            gcongr
        _ = N * Real.log 2 / (n + 1) := by ring
    have hNl : (N : ℝ) * Real.log 2 * (1 + 2 / ε) < n + 1 := by linarith
    have hbase : 0 ≤ (N : ℝ) * Real.log 2 := by positivity
    have hsmall : N * Real.log 2 / ((n : ℝ) + 1) < ε / 2 ∧ N * Real.log 2 / ((n : ℝ) + 1) ≤ 1 := by
      constructor
      · rw [div_lt_iff₀ hnpos]
        have : (N : ℝ) * Real.log 2 * (2 / ε) < n + 1 := by nlinarith
        have h2 : (N : ℝ) * Real.log 2 * (2 / ε) * (ε / 2) = N * Real.log 2 := by field_simp
        nlinarith
      · rw [div_le_one hnpos]; nlinarith [mul_nonneg hbase (by positivity : (0 : ℝ) ≤ 2 / ε)]
    have ht1 : |t| ≤ 1 := ht_abs.trans hsmall.2
    rw [hexp]
    calc |Real.exp t - 1| ≤ 2 * |t| := Real.abs_exp_sub_one_le ht1
      _ ≤ 2 * (N * Real.log 2 / (n + 1)) := by gcongr
      _ < ε := by linarith [hsmall.1]
  · intro q hq
    have hnorm : padicNorm 3 (q * 2 ^ (3 * (N * r)) / 3 ^ (3 * (N * k)))
        = padicNorm 3 q * 27 ^ (N * k) := by
      have h2 : padicNorm 3 ((2 : ℚ) ^ (3 * (N * r))) = 1 := by
        have : ((2 : ℚ) ^ (3 * (N * r))) = ((2 ^ (3 * (N * r)) : ℕ) : ℚ) := by push_cast; rfl
        rw [this, padicNorm.nat_eq_one_iff]
        intro hd
        have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hd
        omega
      have h3 : padicNorm 3 ((3 : ℚ) ^ (3 * (N * k))) = ((27 : ℚ) ^ (N * k))⁻¹ := by
        rw [padicNorm.eq_zpow_of_ne_zero (by positivity), padicValRat.pow,
          show ((3 : ℚ)) = ((3 : ℕ) : ℚ) by norm_num, padicValRat.self (by norm_num)]
        rw [mul_one, zpow_neg, zpow_natCast, pow_mul]
        norm_num
      rw [padicNorm.div, padicNorm.mul, h2, h3, mul_one, div_inv_eq_mul]
    refine ⟨hnorm, ?_⟩
    rw [hnorm]
    have hpos : 0 < padicNorm 3 q * 27 ^ (N * k) :=
      mul_pos (lt_of_le_of_ne (padicNorm.nonneg q) (Ne.symm (padicNorm.ne_zero hq)))
        (by positivity)
    exact one_div_le_one_div_of_le hpos (le_max_right _ _)

/-! ## ATG.10.C03 (3): the strength for a general window -/

section GeneralWindow

open MeasureTheory FourierTransform

variable {d : ℕ}

/-- ATG.10.C03 (3): let the window in the space of the conjugates, `ℝ^d`, be given by an integrable
weight `g` with an integral other than zero (a bounded window that is not negative, of bounded
support and of positive measure is of this kind), and let the strength at the conjugates `z` of a
label be the size of the transform of the window at `z` over its measure. Then along labels whose
conjugates tend to zero the strength tends to one, and along labels whose conjugates grow without
bound it tends to zero. For the labels `c₀ y b^{3n}`, with the conjugates `yᵢ bᵢ^{3n}`: if all
conjugates `bᵢ` of the step are smaller than one in size, the strength tends to one; if one of them
is larger than one, at a place where the conjugate of `y` is not zero (as it is for `y ≠ 0` in the
module), the strength tends to zero. The step need not be a unit. -/
theorem window_strength_limits (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : Integrable g)
    (hg0 : ∫ v, g v ≠ 0) :
    (∀ z : ℕ → EuclideanSpace ℝ (Fin d), Tendsto z atTop (𝓝 0) →
      Tendsto (fun n => ‖𝓕 (fun v => (g v : ℂ)) (z n)‖ / |∫ v, g v|) atTop (𝓝 1)) ∧
    (∀ z : ℕ → EuclideanSpace ℝ (Fin d), Tendsto (fun n => ‖z n‖) atTop atTop →
      Tendsto (fun n => ‖𝓕 (fun v => (g v : ℂ)) (z n)‖ / |∫ v, g v|) atTop (𝓝 0)) ∧
    (∀ y b : Fin d → ℝ, (∀ i, |b i| < 1) →
      Tendsto (fun n : ℕ => ‖𝓕 (fun v => (g v : ℂ))
        (WithLp.toLp 2 fun i => y i * b i ^ (3 * n))‖ / |∫ v, g v|) atTop (𝓝 1)) ∧
    (∀ y b : Fin d → ℝ, (∃ j, 1 < |b j| ∧ y j ≠ 0) →
      Tendsto (fun n : ℕ => ‖𝓕 (fun v => (g v : ℂ))
        (WithLp.toLp 2 fun i => y i * b i ^ (3 * n))‖ / |∫ v, g v|) atTop (𝓝 0)) := by
  have hgc : Integrable fun v => (g v : ℂ) := hg.ofReal
  have hcont : Continuous (𝓕 (fun v => (g v : ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hgc
  have h0 : 𝓕 (fun v => (g v : ℂ)) 0 = ((∫ v, g v : ℝ) : ℂ) := by
    rw [Real.fourier_eq]
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
    exact integral_ofReal
  have habs : 0 < |∫ v, g v| := abs_pos.mpr hg0
  have hRL : Tendsto (𝓕 (fun v => (g v : ℂ))) (Filter.cocompact _) (𝓝 0) := by
    have := tendsto_integral_exp_inner_smul_cocompact (V := EuclideanSpace ℝ (Fin d))
      (fun v => (g v : ℂ))
    refine this.congr fun w => ?_
    rw [Real.fourier_eq]
  have part1 : ∀ z : ℕ → EuclideanSpace ℝ (Fin d), Tendsto z atTop (𝓝 0) →
      Tendsto (fun n => ‖𝓕 (fun v => (g v : ℂ)) (z n)‖ / |∫ v, g v|) atTop (𝓝 1) := by
    intro z hz
    have h1 := ((hcont.tendsto 0).comp hz).norm.div_const |∫ v, g v|
    rw [h0, Complex.norm_real, Real.norm_eq_abs, div_self habs.ne'] at h1
    exact h1
  have part2 : ∀ z : ℕ → EuclideanSpace ℝ (Fin d), Tendsto (fun n => ‖z n‖) atTop atTop →
      Tendsto (fun n => ‖𝓕 (fun v => (g v : ℂ)) (z n)‖ / |∫ v, g v|) atTop (𝓝 0) := by
    intro z hz
    have hz' : Tendsto z atTop (Filter.cocompact _) := by
      rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
      exact hz
    have h1 := (hRL.comp hz').norm.div_const |∫ v, g v|
    simpa using h1
  refine ⟨part1, part2, fun y b hb => part1 _ ?_, fun y b hb => part2 _ ?_⟩
  · have hpi : Tendsto (fun n : ℕ => fun i => y i * b i ^ (3 * n)) atTop (𝓝 (0 : Fin d → ℝ)) := by
      rw [tendsto_pi_nhds]
      intro i
      have h3 : |b i ^ 3| < 1 := by
        rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) (hb i) (by norm_num)
      have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one h3).const_mul (y i)
      simpa [pow_mul] using this
    have := (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).tendsto 0 |>.comp hpi
    simpa [Function.comp_def] using this
  · obtain ⟨j, hj, hy⟩ := hb
    have hgrow : Tendsto (fun n : ℕ => |y j| * (|b j| ^ 3) ^ n) atTop atTop := by
      have h3 : 1 < |b j| ^ 3 := one_lt_pow₀ hj (by norm_num)
      exact (tendsto_pow_atTop_atTop_of_one_lt h3).const_mul_atTop (abs_pos.mpr hy)
    refine tendsto_atTop_mono (fun n => ?_) hgrow
    have := PiLp.norm_apply_le (WithLp.toLp 2 fun i => y i * b i ^ (3 * n) :
      EuclideanSpace ℝ (Fin d)) j
    simpa [abs_mul, abs_pow, pow_mul] using this

end GeneralWindow

/-! ## ATG.09.T04 (5): the common volume of two balls is convex in the distance -/

/-- ATG.09.T04 (5), first sentence of the proof: the function of the distance `r ≥ 0` that the
proof of (1) gives for the common volume of two balls of the radius `ρ ≥ 0`,
`(π/12)(4ρ + r)(2ρ - r)²` for `r ≤ 2ρ` and zero beyond, is convex in `r`. With
`sum_over_blocks_convex` every sum of these terms with weights that are not negative is convex. -/
theorem common_volume_convex {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ConvexOn ℝ (Set.Ici 0) fun r : ℝ =>
      if r ≤ 2 * ρ then Real.pi / 12 * ThreeScales.overlap ρ r else 0 := by
  set p : ℝ → ℝ := fun r => Real.pi / 12 * ThreeScales.overlap ρ r with hp
  have hpi := Real.pi_pos
  have hpconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) p := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
    have h3 := (convexOn_pow 3).2 hx hy ha hb hab
    simp only [smul_eq_mul, hp, ThreeScales.overlap_poly] at h3 ⊢
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ Real.pi / 12)]
  have hpanti : AntitoneOn p (Set.Icc 0 (2 * ρ)) := by
    intro x hx y hy hxy
    simp only [hp, ThreeScales.overlap_poly]
    have h1 : 0 ≤ (y - x) * (12 * ρ ^ 2 - (x ^ 2 + x * y + y ^ 2)) := by
      apply mul_nonneg (by linarith)
      nlinarith [hx.1, hx.2, hy.1, hy.2, mul_nonneg hx.1 hy.1]
    nlinarith [mul_nonneg hpi.le h1]
  set f : ℝ → ℝ := fun r => min r (2 * ρ) with hf
  have himg : f '' Set.Ici 0 ⊆ Set.Icc 0 (2 * ρ) := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨le_min hr (by linarith), min_le_right _ _⟩
  have hfconc : ConcaveOn ℝ (Set.Ici (0 : ℝ)) f :=
    (concaveOn_id (convex_Ici 0)).inf (concaveOn_const (2 * ρ) (convex_Ici 0))
  have hcx : Convex ℝ (f '' Set.Ici 0) := by
    apply Real.convex_iff_isPreconnected.mpr
    exact (convex_Ici (0 : ℝ)).isPreconnected.image f (by fun_prop : Continuous f).continuousOn
  have hcomp := ConvexOn.comp_concaveOn (hpconv.subset (himg.trans Set.Icc_subset_Ici_self) hcx)
    hfconc (hpanti.mono himg)
  refine hcomp.congr fun r _ => ?_
  simp only [Function.comp_apply, hf, hp]
  split_ifs with h
  · rw [min_eq_left h]
  · rw [min_eq_right (by linarith), ThreeScales.overlap]; ring

/-! ## ATG.02.X02 (1): rational functions -/

/-- ATG.02.X02 (1): in the field `ℚ(t)` of rational functions, with the order of vanishing at
`t = 0` as depth, every rational integer other than zero has the depth zero (its valuation is one)
and is a unit: no rational prime has a positive depth. -/
theorem rational_functions_no_prime_of_positive_depth (n : ℤ) (hn : n ≠ 0) :
    (Polynomial.idealX ℚ).valuation (RatFunc ℚ) ((n : ℤ) : RatFunc ℚ) = 1 ∧
    IsUnit ((n : ℤ) : RatFunc ℚ) := by
  refine ⟨?_, isUnit_iff_ne_zero.mpr (by exact_mod_cast hn)⟩
  have h : ((n : ℤ) : RatFunc ℚ) = algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C (n : ℚ)) := by
    simp
  rw [h, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmem
  rw [Polynomial.idealX, Ideal.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have := congrArg (Polynomial.eval 0) hc
  simp at this
  exact hn this

/-! ## ATG.10.T04: the characters of the combined operations -/

/-- ATG.10.T04 (1), (2), the characters: in the labels (turn, wave number) the operation `1/k` of a
turn together with `j/k` of the period is the turn `(1/k, j/k)`, and it leaves the label `(m, Q)`
unchanged exactly when `k ∣ m + jQ`; in the labels (turn, number `z` of factors along the axis) the
operation `1/k` of a turn together with the reflection, which multiplies by `(-1)^z`, is the turn
`(1/k, 1/2)`, and it leaves `(m, z)` unchanged exactly when `2k ∣ 2m + kz`. Both are turns in
`ℤ²`, so that `lattice_of_operation` gives the containment and the equality for both. -/
theorem operation_characters (k : ℤ) (hk : k ≠ 0) (j : ℤ) (n : Fin 2 → ℤ) :
    (ManyLabels.Fixes ![1 / (k : ℝ), (j : ℝ) / k] n ↔ k ∣ n 0 + j * n 1) ∧
    (ManyLabels.Fixes ![1 / (k : ℝ), 1 / 2] n ↔ 2 * k ∣ 2 * n 0 + k * n 1) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  constructor
  · unfold ManyLabels.Fixes
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : ((n 0 : ℝ) + j * n 1) = k * m := by
        field_simp at hm; linarith
      exact_mod_cast this
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : ((n 0 : ℝ) + j * n 1) = k * m := by exact_mod_cast hm
      field_simp; linarith
  · unfold ManyLabels.Fixes
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : (2 * (n 0 : ℝ) + k * n 1) = 2 * k * m := by
        field_simp at hm; linarith
      exact_mod_cast this
    · rintro ⟨m, hm⟩
      refine ⟨m, ?_⟩
      have : (2 * (n 0 : ℝ) + k * n 1) = 2 * k * m := by exact_mod_cast hm
      field_simp; linarith

/-! ## ATG.03.C08: the example at small and at large scale -/

/-- ATG.03.C08, the example at small and at large scale: for a diagonal tensor of three terms with
the exponents `0`, `a`, `b` at the prime two the loss is
`L(λ) = w log (3 / (1 + 2^{-λ a/w} + 2^{-λ b/w}))`, `w > 0`. Its slope at the scale zero is
`((a + b)/3) log 2`, and `L(λ)/λ` tends to zero at large scale. For the exponents `1, 5` of
`D(1, 2, 32)` and `3, 3` of `D(1, 8, 8)` the slope is `2 log 2` in both cases: the two limits do
not tell the tensors apart. -/
theorem diagonal_example_small_and_large_scale {w : ℝ} (hw : 0 < w) (a b : ℕ) :
    HasDerivAt (fun l : ℝ => w * Real.log (3 / (1 + (2 : ℝ) ^ (-(l * a / w))
      + (2 : ℝ) ^ (-(l * b / w))))) (((a : ℝ) + b) / 3 * Real.log 2) 0 ∧
    Tendsto (fun l : ℝ => w * Real.log (3 / (1 + (2 : ℝ) ^ (-(l * a / w))
      + (2 : ℝ) ^ (-(l * b / w)))) / l) atTop (𝓝 0) ∧
    (((1 : ℕ) : ℝ) + (5 : ℕ)) / 3 * Real.log 2 = 2 * Real.log 2 ∧
    (((3 : ℕ) : ℝ) + (3 : ℕ)) / 3 * Real.log 2 = 2 * Real.log 2 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, by push_cast; ring, by push_cast; ring⟩
  · have hterm : ∀ c : ℕ, HasDerivAt (fun l : ℝ => (2 : ℝ) ^ (-(l * c / w)))
        (-(c / w) * Real.log 2) 0 := by
      intro c
      have h1 : HasDerivAt (fun l : ℝ => -(l * c / w)) (-(c / w)) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const ((c : ℝ) / w)).neg
        refine (this.congr_of_eventuallyEq ?_).congr_deriv (by ring)
        exact Filter.Eventually.of_forall fun l => by simp only [id, Pi.neg_apply]; ring
      have := h1.const_rpow h2
      refine this.congr_deriv ?_
      simp; ring
    have hS : HasDerivAt (fun l : ℝ => 1 + (2 : ℝ) ^ (-(l * a / w)) + (2 : ℝ) ^ (-(l * b / w)))
        (-(a / w) * Real.log 2 + -(b / w) * Real.log 2) 0 := by
      have := ((hterm a).const_add 1).add (hterm b)
      exact this.congr_deriv (by ring)
    have hS0 : (1 : ℝ) + (2 : ℝ) ^ (-((0 : ℝ) * a / w)) + (2 : ℝ) ^ (-((0 : ℝ) * b / w)) = 3 := by
      simp; norm_num
    have hq := (hasDerivAt_const (0 : ℝ) (3 : ℝ)).div hS (by rw [hS0]; norm_num)
    have hlog := (hq.log (by rw [Pi.div_apply, hS0]; norm_num)).const_mul w
    refine hlog.congr_deriv ?_
    rw [Pi.div_apply, hS0]
    field_simp
    ring
  · have hbound : ∀ l : ℝ, 0 < l →
        |w * Real.log (3 / (1 + (2 : ℝ) ^ (-(l * a / w)) + (2 : ℝ) ^ (-(l * b / w)))) / l|
          ≤ w * Real.log 3 / l := by
      intro l hl
      have ha0 : 0 < (2 : ℝ) ^ (-(l * a / w)) := Real.rpow_pos_of_pos h2 _
      have hb0 : 0 < (2 : ℝ) ^ (-(l * b / w)) := Real.rpow_pos_of_pos h2 _
      have ha1 : (2 : ℝ) ^ (-(l * a / w)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
          have : 0 ≤ l * a / w := by positivity
          linarith)
      have hb1 : (2 : ℝ) ^ (-(l * b / w)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
          have : 0 ≤ l * b / w := by positivity
          linarith)
      set S := 1 + (2 : ℝ) ^ (-(l * a / w)) + (2 : ℝ) ^ (-(l * b / w)) with hS
      have hSpos : 0 < S := by positivity
      have hlo : 0 ≤ Real.log (3 / S) :=
        Real.log_nonneg (by rw [le_div_iff₀ hSpos]; linarith)
      have hhi : Real.log (3 / S) ≤ Real.log 3 :=
        Real.log_le_log (by positivity) (by rw [div_le_iff₀ hSpos]; nlinarith)
      rw [abs_of_nonneg (by positivity)]
      gcongr
    have hlim : Tendsto (fun l : ℝ => w * Real.log 3 / l) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Filter.Eventually.of_forall fun l => abs_nonneg _) ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with l hl
    exact hbound l hl

end ArithmeticTensor.CoverageRemainder
