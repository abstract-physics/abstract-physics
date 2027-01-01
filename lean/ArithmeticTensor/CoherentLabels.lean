import Mathlib

/-!
# Coherent labels: superconductivity

The topical paper on arithmetic tensor geometry, chapter 12.

* `common_label` — a set of labels has one common label `g`; a property that holds on a subgroup of
  the labels holds on the set exactly when it holds at `g`.
* `residual_phases_iff` — a phase leaves a state unchanged exactly when it acts as the identity on
  every coherent label.
* `residual_phases_common_label`, `flux_condition_common_label` — both conditions at the common label.
* `exchange_odd_not_coherent` — a quantity that changes sign under exchange with its distant copies has
  no coherent value.
* `product_coherent`, `coherent_labels_all_multiples` — where distant quantities are independent the
  coherent labels are all multiples of the common label.
* `common_label_even`, `loss_at_two` — if all coherent labels are even, the loss at two is at least one.
* `losses_grow`, `four_then_six` — where coherence is only lost, no loss at a prime decreases.
* `number_of_stages` — a succession of stages is bounded by the number of prime factors.
* `winding_constant` — the winding on a ring of links changes only when a link passes half a turn.
* `three_readings`, `film_relation` — period, frequency and stiffness read the same label.
-/

namespace ArithmeticTensor.CoherentLabels

open Filter Topology

/-- One common label for a set of labels, finite or not. -/
theorem common_label (S : Set ℤ) :
    ∃ g : ℕ, (∀ n ∈ S, (g : ℤ) ∣ n) ∧ ∀ Q : AddSubgroup ℤ, S ⊆ Q ↔ (g : ℤ) ∈ Q := by
  obtain ⟨⟨a, haS⟩, ha⟩ := (Int.subgroup_cyclic (AddSubgroup.closure S)).exists_generator
  have hz : AddSubgroup.closure S = AddSubgroup.zmultiples (a.natAbs : ℤ) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (ha ⟨x, hx⟩)
      have hk' : k • a = x := congrArg Subtype.val hk
      rw [Int.mem_zmultiples_iff, Int.natAbs_dvd]
      exact ⟨k, by rw [← hk', smul_eq_mul, mul_comm]⟩
    · rw [AddSubgroup.zmultiples_le]
      rcases Int.natAbs_eq a with e | e
      · rw [← e]; exact haS
      · rw [show (a.natAbs : ℤ) = -a by omega]; exact neg_mem haS
  refine ⟨a.natAbs, fun n hn => ?_, fun Q => ?_⟩
  · have := AddSubgroup.subset_closure hn
    rw [hz] at this
    exact Int.mem_zmultiples_iff.mp this
  · rw [← AddSubgroup.closure_le, hz, AddSubgroup.zmultiples_le]

/-- `α z` turns the phase; `L n` is the space of the quantities with label `n`. -/
theorem residual_phases_iff {V : Type*} [AddCommGroup V] [Module ℂ V] (L : ℤ → Submodule ℂ V)
    (hL : ⨆ n, L n = ⊤) (α : ℂˣ → V →ₗ[ℂ] V)
    (hα : ∀ z n, ∀ a ∈ L n, α z a = ((z ^ n : ℂˣ) : ℂ) • a) (ω : V →ₗ[ℂ] ℂ) (z : ℂˣ) :
    (∀ a, ω (α z a) = ω a) ↔ ∀ n, (∃ a ∈ L n, ω a ≠ 0) → z ^ n = 1 := by
  constructor
  · rintro h n ⟨a, ha, h0⟩
    have h1 := h a
    rw [hα z n a ha, map_smul, smul_eq_mul] at h1
    have h2 : ((z ^ n : ℂˣ) : ℂ) = 1 := mul_right_cancel₀ h0 (by rw [h1, one_mul])
    exact Units.ext (by simpa using h2)
  · intro h a
    have ha : a ∈ ⨆ n, L n := hL ▸ Submodule.mem_top
    induction ha using Submodule.iSup_induction' with
    | mem n x hx =>
      rw [hα z n x hx, map_smul, smul_eq_mul]
      by_cases h0 : ω x = 0
      · rw [h0, mul_zero]
      · rw [h n ⟨x, hx, h0⟩]; simp
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- The labels on which a phase acts as the identity. -/
def fixedLabels (z : ℂˣ) : AddSubgroup ℤ where
  carrier := {n | z ^ n = 1}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [zpow_add, ha, hb, one_mul]
  neg_mem' := by intro a ha; simp only [Set.mem_ofPred_eq] at *; rw [zpow_neg, ha, inv_one]

/-- The labels for which a flux `x`, in periods of the unit, closes the phase. -/
def closedLabels (x : ℝ) : AddSubgroup ℤ where
  carrier := {n | ∃ k : ℤ, (n : ℝ) * x = k}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨k + l, by push_cast; rw [add_mul, hk, hl]⟩
  neg_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨-k, by push_cast; rw [neg_mul, hk]⟩

/-- One label decides which phases act as the identity and which fluxes close the phases. -/
theorem residual_phases_common_label (S : Set ℤ) :
    ∃ g : ℕ, (∀ n ∈ S, (g : ℤ) ∣ n) ∧ (∀ z : ℂˣ, (∀ n ∈ S, z ^ n = 1) ↔ z ^ g = 1) ∧
      ∀ x : ℝ, (∀ n ∈ S, ∃ k : ℤ, (n : ℝ) * x = k) ↔ ∃ k : ℤ, (g : ℝ) * x = k := by
  obtain ⟨g, h1, h2⟩ := common_label S
  refine ⟨g, h1, fun z => ?_, fun x => ?_⟩
  · have := h2 (fixedLabels z)
    simpa [fixedLabels, Set.subset_def] using this
  · have := h2 (closedLabels x)
    simpa [closedLabels, Set.subset_def] using this

/-- A quantity that anticommutes with its distant copies, in a state in which distant quantities are
independent, has mean zero. -/
theorem exchange_odd_not_coherent {R : Type*} [Ring R] [Algebra ℂ R] (ω : R →ₗ[ℂ] ℂ) (a : R)
    (b : ℕ → R) (hodd : ∀ j, a * b j = -(b j * a)) (hω : ∀ j, ω (b j) = ω a)
    (h1 : Tendsto (fun j => ω (a * b j) - ω a * ω (b j)) atTop (𝓝 0))
    (h2 : Tendsto (fun j => ω (b j * a) - ω (b j) * ω a) atTop (𝓝 0)) : ω a = 0 := by
  have h3 := h1.add h2
  have h4 : (fun j => ω (a * b j) - ω a * ω (b j) + (ω (b j * a) - ω (b j) * ω a))
      = fun _ => -(2 * (ω a * ω a)) := by
    funext j; rw [hodd, map_neg, hω]; ring
  rw [h4, add_zero] at h3
  have h5 := tendsto_nhds_unique h3 tendsto_const_nhds
  have h6 : ω a * ω a = 0 := by linear_combination (1 / 2) * h5
  exact mul_self_eq_zero.mp h6

/-- Where distant quantities are independent, the product of a coherent quantity with a distant copy of
another is coherent. -/
theorem product_coherent {R : Type*} [Ring R] [Algebra ℂ R] (ω : R →ₗ[ℂ] ℂ) (a : R) (b : ℕ → R) (c : ℂ)
    (ha : ω a ≠ 0) (hc : c ≠ 0) (hb : ∀ j, ω (b j) = c)
    (h : Tendsto (fun j => ω (a * b j) - ω a * ω (b j)) atTop (𝓝 0)) : ∃ j, ω (a * b j) ≠ 0 := by
  by_contra hn
  push_neg at hn
  have h1 : (fun j => ω (a * b j) - ω a * ω (b j)) = fun _ => -(ω a * c) := by
    funext j; rw [hn, hb, zero_sub]
  rw [h1] at h
  exact mul_ne_zero ha hc (neg_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h))

/-- A set of labels that contains sums and opposites consists of all multiples of one label. -/
theorem coherent_labels_all_multiples (S : Set ℤ) (h0 : (0 : ℤ) ∈ S)
    (hadd : ∀ n ∈ S, ∀ m ∈ S, n + m ∈ S) (hneg : ∀ n ∈ S, -n ∈ S) :
    ∃ g : ℕ, ∀ n : ℤ, n ∈ S ↔ (g : ℤ) ∣ n := by
  obtain ⟨g, h1, h2⟩ := common_label S
  let Q : AddSubgroup ℤ := ⟨⟨⟨S, fun {a b} ha hb => hadd a ha b hb⟩, h0⟩, fun {a} ha => hneg a ha⟩
  have hg : (g : ℤ) ∈ Q := (h2 Q).mp fun _ h => h
  refine ⟨g, fun n => ⟨h1 n, ?_⟩⟩
  rintro ⟨k, rfl⟩
  have := Q.zsmul_mem hg k
  rw [smul_eq_mul, mul_comm] at this
  exact this

/-- The labels coherent in both of two states, with the common labels `g` and `h`, are the multiples of
their least common multiple. -/
theorem labels_of_both (g h : ℕ) (n : ℤ) : (g : ℤ) ∣ n ∧ (h : ℤ) ∣ n ↔ ((Nat.lcm g h : ℕ) : ℤ) ∣ n := by
  rw [Int.natCast_dvd, Int.natCast_dvd, Int.natCast_dvd, Nat.lcm_dvd_iff]

theorem common_label_even {S : Set ℤ} {g : ℕ}
    (hg : ∀ Q : AddSubgroup ℤ, S ⊆ Q ↔ (g : ℤ) ∈ Q) (h : ∀ n ∈ S, Even n) : 2 ∣ g := by
  have h1 : S ⊆ AddSubgroup.zmultiples (2 : ℤ) := fun n hn =>
    Int.mem_zmultiples_iff.mpr (even_iff_two_dvd.mp (h n hn))
  have h2 := Int.mem_zmultiples_iff.mp ((hg _).mp h1)
  exact_mod_cast h2

theorem loss_at_two {g : ℕ} (h0 : g ≠ 0) (h : 2 ∣ g) : 1 ≤ g.factorization 2 :=
  (Nat.prime_two.dvd_iff_one_le_factorization h0).mp h

/-- If every label coherent in the second state is coherent in the first, the first common label
divides the second and no loss at a prime decreases. -/
theorem losses_grow {S S' : Set ℤ} {g g' : ℕ} (hg : ∀ n ∈ S, (g : ℤ) ∣ n)
    (hg' : ∀ Q : AddSubgroup ℤ, S' ⊆ Q ↔ (g' : ℤ) ∈ Q) (h : S' ⊆ S) (h0 : g' ≠ 0) :
    g ∣ g' ∧ ∀ p, g.factorization p ≤ g'.factorization p := by
  have h1 : S' ⊆ AddSubgroup.zmultiples (g : ℤ) := fun n hn => Int.mem_zmultiples_iff.mpr (hg n (h hn))
  have h2 : g ∣ g' := by exact_mod_cast Int.mem_zmultiples_iff.mp ((hg' _).mp h1)
  have h3 : g ≠ 0 := fun e => h0 (by simpa [e] using h2)
  exact ⟨h2, fun p => (Nat.factorization_le_iff_dvd h3 h0).mpr h2 p⟩

/-- From the common label four to six the loss at two decreases; with both present the label is two. -/
theorem four_then_six :
    ¬ (4 ∣ 6) ∧ Nat.gcd 4 6 = 2 ∧ Nat.factorization 6 2 < Nat.factorization 4 2 := by
  have h4 : Nat.factorization 4 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.prime_two.factorization_pow]; simp
  have h6 : Nat.factorization 6 2 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.prime_two.factorization, Nat.prime_three.factorization]
    simp
  exact ⟨by norm_num, by norm_num, by omega⟩

/-- A succession of `k` changes, in each of which the common label changes to a proper multiple, has
at most as many steps as the last label has more prime factors than the first. -/
theorem number_of_stages (f : ℕ → ℕ) (k : ℕ) (h0 : ∀ i ≤ k, f i ≠ 0)
    (h : ∀ i < k, f i ∣ f (i + 1) ∧ f i ≠ f (i + 1)) :
    (f 0).primeFactorsList.length + k ≤ (f k).primeFactorsList.length := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun i hi => h0 i (by omega)) (fun i hi => h i (by omega))
    obtain ⟨⟨c, hc⟩, hne⟩ := h k (by omega)
    have hk := h0 k (by omega)
    have hc0 : c ≠ 0 := by rintro rfl; exact h0 (k + 1) le_rfl (by simpa using hc)
    have hc1 : c ≠ 1 := by rintro rfl; exact hne (by simpa using hc.symm)
    have h2 := (Nat.perm_primeFactorsList_mul hk hc0).length_eq
    rw [← hc, List.length_append] at h2
    have h3 : 0 < c.primeFactorsList.length := by
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hc1
      exact List.length_pos_of_mem ((Nat.mem_primeFactorsList hc0).mpr ⟨hp, hd⟩)
    omega

/-- The differences of phase on the links of a ring vary continuously and add to an integer number of
turns: the number is constant. -/
theorem winding_constant {N : ℕ} (d : Fin N → ℝ → ℝ) (hd : ∀ i, Continuous (d i)) (w : ℝ → ℤ)
    (h : ∀ t, ∑ i, d i t = 2 * Real.pi * w t) (t t' : ℝ) : w t = w t' := by
  have hc : Continuous fun t => ((w t : ℤ) : ℝ) := by
    have : (fun t => ((w t : ℤ) : ℝ)) = fun t => (∑ i, d i t) / (2 * Real.pi) := by
      funext t; rw [h]; field_simp
    rw [this]
    exact (show Continuous fun t => ∑ i, d i t by fun_prop).div_const _
  have hw : Continuous w := Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr hc
  exact PreconnectedSpace.constant inferInstance hw

/-- With the period `P / g`, the frequency under a voltage `V` and the period multiply to `V`. -/
theorem three_readings {P V g : ℝ} (hP : P ≠ 0) (hg : g ≠ 0) :
    (g * V / P) * (P / g) = V ∧ P / (P / g) = g := by
  constructor <;> field_simp

/-- The temperature at which free vortices of the common label `g` appear in a film, with the
stiffness `J` of the phase of the unit, through the measured period. -/
theorem film_relation {J T P g : ℝ} (hP : P ≠ 0) (hg : g ≠ 0)
    (h : Real.pi * J / g ^ 2 - 2 * T = 0) : T = Real.pi / 2 * J * ((P / g) / P) ^ 2 := by
  have : T = Real.pi * J / g ^ 2 / 2 := by linarith
  rw [this]; field_simp

open Matrix in
/-- A mode of the static field in coherent matter: the curl of the current is opposite to the field, the
curl of the field is `κ` times the current, the field has no divergence. The square of the vector of the
mode is then `κ n q² / m`: real and positive, so that the field falls off and does not oscillate. -/
theorem field_in_coherent_matter (s B C : Fin 3 → ℂ) (κ D : ℂ) (h1 : crossProduct s B = κ • C)
    (h2 : s ⬝ᵥ B = 0) (h3 : crossProduct s C = -D • B) : (s ⬝ᵥ s) • B = (κ * D) • B := by
  have e : crossProduct s (crossProduct s B) = (s ⬝ᵥ B) • s - (s ⬝ᵥ s) • B := by
    ext i; fin_cases i <;>
      simp [crossProduct, dotProduct, Fin.sum_univ_three] <;> ring
  rw [h2, zero_smul, zero_sub, h1, map_smul, h3] at e
  rw [← neg_neg ((s ⬝ᵥ s) • B), ← e, smul_smul, ← neg_smul]
  congr 1; ring

/-- The circulation of the current and the flux add to an integer multiple of `h / q`. -/
theorem flux_and_circulation {n q m hbar Φ circ : ℝ} (w : ℤ) (hn : n ≠ 0) (hq : q ≠ 0) (hm : m ≠ 0)
    (h : circ = n * q / m * (hbar * (2 * Real.pi * w) - q * Φ)) :
    Φ + m / (n * q ^ 2) * circ = w * (2 * Real.pi * hbar / q) := by
  rw [h]; field_simp; ring

end ArithmeticTensor.CoherentLabels
