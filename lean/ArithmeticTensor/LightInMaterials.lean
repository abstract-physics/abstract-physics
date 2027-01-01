/-
Copyright (c) 2026 Zhoumin Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Light in materials: lattices of labels, quotients and conversions

Formal part of chapter 17, section 2.1.

A system of light has labels in an additive group `L` (for `r` commuting turns, `ℤ^r`). A material
is a body whose own labels generate a subgroup `M`; a conversion from the total label `x` to the
total label `y` is *allowed* if `x - y ∈ M`.

General statements
* `allowed_iff_quotient` — allowed exactly when the labels agree in the quotient `L ⧸ M`.
* `allowed_refl`, `allowed_symm`, `allowed_trans`, `allowed_add`, `allowed_nsmul`.
* `outputs_of_pump` — the outputs reachable from a pump with the lattice `G` are `G ⊔ M`.
* `kept_by_both` — a reading (a homomorphism) is kept by pump and material together exactly when it
  is kept by each: the dual of the sum of lattices is the intersection of the kept turns.
* `sum_of_lattices` — for one turn, `gℤ + kℤ = gcd(g,k)ℤ`.
* `prime_by_prime_six`, `prime_by_prime` — a rule modulo a product of coprime numbers is the
  conjunction of the rules modulo the factors.
* `harmonic_map_bijective_iff` — the map of the kept labels under the `h`-th harmonic is a
  bijection exactly when `h` is prime to `k`.

Rotations of crystals
* `rule_two`, `rule_three`, `rule_four`, `rule_six` — the harmonics of circular light.
* `second_harmonic_three_fold`, `third_harmonic_three_fold`, `sense_four`, `sense_six`.
* `crystal_orders_units` — among `1 ≤ k < 40`, the orders `1, 2, 3, 4, 6` are exactly those for
  which every class prime to `k` is `1` or `-1`; `five_has_other_units`.
* `winding_five`, `patch_three` — light with a winding number.
* `odd_class_three`, `no_self_reverse_even` — classes of the odd kind.

Combined operations
* `bicircular_lattice`, `bicircular_in_material`, `bicircular_cases` — a rotation combined with a
  shift in time.
* `screw_lattice`, `screw_is_shear`, `screw_three_one` — a rotation combined with a shift in place.
* `rotoreflection_even`, `rotoreflection_odd` — a rotation combined with a reflection.
* `helix_lattice` — the helical structure.

The scale
* `two_pow_ne_three_pow`, `prime_pow_ne` — steps of the scale by different primes never meet.
* `whole_scale_factor_is_unit` — an invertible change of description of two cycles has no whole
  scale factor other than `±1`.
* `inflation_golden`, `inflation_silver` — the scale steps of two quasi-periodic chains.
* `half_doubling_square`, `half_tripling_triangle`, `triangle_step_is_mul` — a scale step with a
  turn that carries a lattice into itself.
* `harmonic_losses_add` — losses add under the harmonic map.
* `mismatch_has_zero` — a continuous periodic function meets each of its shifts.

Collective states
* `comb_lattice`, `comb_total_rate`, `two_senses_lattice`, `pair_light_even`,
  `patches_on_lattices`.
-/

namespace ArithmeticTensor.LightInMaterials

/-! ## The general theorem -/

section General

variable {L : Type*} [AddCommGroup L]

/-- A conversion from the total label `x` to the total label `y` in a material with lattice `M`. -/
def Allowed (M : AddSubgroup L) (x y : L) : Prop := x - y ∈ M

theorem allowed_iff_quotient (M : AddSubgroup L) (x y : L) :
    Allowed M x y ↔ (QuotientAddGroup.mk x : L ⧸ M) = QuotientAddGroup.mk y := by
  unfold Allowed
  rw [QuotientAddGroup.eq]
  constructor
  · intro h
    have := M.neg_mem h
    simpa [sub_eq_add_neg, add_comm] using this
  · intro h
    have := M.neg_mem h
    simpa [sub_eq_add_neg, add_comm] using this

theorem allowed_refl (M : AddSubgroup L) (x : L) : Allowed M x x := by
  simp [Allowed]

theorem allowed_symm {M : AddSubgroup L} {x y : L} (h : Allowed M x y) : Allowed M y x := by
  unfold Allowed at *
  simpa using M.neg_mem h

theorem allowed_trans {M : AddSubgroup L} {x y z : L} (h₁ : Allowed M x y) (h₂ : Allowed M y z) :
    Allowed M x z := by
  unfold Allowed at *
  simpa using M.add_mem h₁ h₂

/-- Two allowed conversions side by side are an allowed conversion. -/
theorem allowed_add {M : AddSubgroup L} {x y x' y' : L} (h₁ : Allowed M x y)
    (h₂ : Allowed M x' y') : Allowed M (x + x') (y + y') := by
  unfold Allowed at *
  have := M.add_mem h₁ h₂
  convert this using 1
  abel

/-- An allowed conversion repeated `n` times is allowed. -/
theorem allowed_nsmul {M : AddSubgroup L} {x y : L} (n : ℕ) (h : Allowed M x y) :
    Allowed M (n • x) (n • y) := by
  unfold Allowed at *
  rw [← nsmul_sub]
  exact M.nsmul_mem h n

/-- The total labels that a pump with the lattice `G` can give in a material with the lattice `M`
are the labels of `G ⊔ M`. -/
theorem outputs_of_pump (G M : AddSubgroup L) (y : L) :
    (∃ x ∈ G, Allowed M x y) ↔ y ∈ G ⊔ M := by
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, y - x, by simpa using M.neg_mem h, by abel⟩
  · rintro ⟨x, hx, z, hz, rfl⟩
    exact ⟨x, hx, by simpa [Allowed] using M.neg_mem hz⟩

/-- A reading is kept by the pump and the material together exactly when it is kept by each. -/
theorem kept_by_both {A : Type*} [AddCommGroup A] (G M : AddSubgroup L) (χ : L →+ A) :
    G ⊔ M ≤ χ.ker ↔ G ≤ χ.ker ∧ M ≤ χ.ker := sup_le_iff

end General

/-- For one turn the sum of the lattices `gℤ` and `kℤ` is `gcd(g,k)ℤ`. -/
theorem sum_of_lattices (g k n : ℤ) :
    (∃ x y : ℤ, n = x * g + y * k) ↔ (Int.gcd g k : ℤ) ∣ n := by
  constructor
  · rintro ⟨x, y, rfl⟩
    exact dvd_add (Dvd.dvd.mul_left (Int.gcd_dvd_left g k) x)
      (Dvd.dvd.mul_left (Int.gcd_dvd_right g k) y)
  · rintro ⟨c, rfl⟩
    refine ⟨c * Int.gcdA g k, c * Int.gcdB g k, ?_⟩
    rw [Int.gcd_eq_gcd_ab g k]
    ring

theorem prime_by_prime_six (a b : ℤ) : (6 ∣ a - b) ↔ (2 ∣ a - b) ∧ (3 ∣ a - b) := by
  omega

theorem prime_by_prime {m n : ℤ} (h : IsCoprime m n) (a : ℤ) :
    m * n ∣ a ↔ m ∣ a ∧ n ∣ a :=
  ⟨fun H => ⟨dvd_trans (dvd_mul_right m n) H, dvd_trans (dvd_mul_left n m) H⟩,
    fun H => h.mul_dvd H.1 H.2⟩

/-- The `h`-th harmonic acts on the labels kept modulo `k` by multiplication; this is a bijection
exactly when `h` is prime to `k`. -/
theorem harmonic_map_bijective_iff (k h : ℕ) :
    Function.Bijective (fun x : ZMod k => (h : ZMod k) * x) ↔ h.Coprime k := by
  rw [← ZMod.isUnit_iff_coprime]
  constructor
  · intro hb
    obtain ⟨x, hx⟩ := hb.2 1
    exact IsUnit.of_mul_eq_one x hx
  · intro hu
    obtain ⟨u, hu⟩ := hu
    rw [← hu]
    exact Units.mulLeft_bijective u

/-! ## Rotations of crystals: circular light of the sense `+1`, `h` parts in, one out -/

theorem rule_two (h : ℤ) : (2 ∣ h - 1 ∨ 2 ∣ h + 1) ↔ ¬ 2 ∣ h := by omega

theorem rule_three (h : ℤ) : (3 ∣ h - 1 ∨ 3 ∣ h + 1) ↔ ¬ 3 ∣ h := by omega

theorem rule_four (h : ℤ) : (4 ∣ h - 1 ∨ 4 ∣ h + 1) ↔ ¬ 2 ∣ h := by omega

theorem rule_six (h : ℤ) : (6 ∣ h - 1 ∨ 6 ∣ h + 1) ↔ ¬ 2 ∣ h ∧ ¬ 3 ∣ h := by
  have : h % 6 = 0 ∨ h % 6 = 1 ∨ h % 6 = 2 ∨ h % 6 = 3 ∨ h % 6 = 4 ∨ h % 6 = 5 := by omega
  rcases this with h0 | h0 | h0 | h0 | h0 | h0 <;> omega

/-- In a three-fold material two parts of one sense give one of the other sense. -/
theorem second_harmonic_three_fold {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) :
    3 ∣ 2 * s - s' ↔ s' = -s := by
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> omega

/-- In a three-fold material three parts of one sense give no single part of either sense. -/
theorem third_harmonic_three_fold {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) :
    ¬ 3 ∣ 3 * s - s' := by
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> omega

/-- Four-fold: the harmonics `4m + 1` have the sense of the pump, those `4m - 1` the other. -/
theorem sense_four (h : ℤ) {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) :
    4 ∣ h * s - s' ↔ (4 ∣ h - 1 ∧ s' = s) ∨ (4 ∣ h + 1 ∧ s' = -s) := by
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> omega

theorem sense_six (h : ℤ) {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) :
    6 ∣ h * s - s' ↔ (6 ∣ h - 1 ∧ s' = s) ∨ (6 ∣ h + 1 ∧ s' = -s) := by
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> omega

/-- Among the orders below forty, `1, 2, 3, 4, 6` are exactly those for which every class prime to
the order is the class of `1` or of `-1`. -/
theorem crystal_orders_units :
    ∀ k < 40, 0 < k →
      ((∀ h < k, Nat.Coprime h k → (h % k = 1 % k ∨ (h + 1) % k = 0)) ↔
        (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6)) := by
  decide

theorem five_has_other_units : Nat.Coprime 2 5 ∧ 2 % 5 ≠ 1 % 5 ∧ (2 + 1) % 5 ≠ 0 := by decide

/-- Five-fold structure, circular pump of the sense `+1` without winding: the second harmonic has
a total label `2` modulo `5`; with the sense `s'` and the winding `l` of least size it is
`(1, 1)` or `(-1, -2)`. -/
theorem winding_five {s' l : ℤ} (hs' : s' = 1 ∨ s' = -1) (hl : -2 ≤ l ∧ l ≤ 2) :
    5 ∣ 2 - (s' + l) ↔ (s' = 1 ∧ l = 1) ∨ (s' = -1 ∧ l = -2) := by
  rcases hs' with rfl | rfl <;> omega

/-- A single three-fold patch (only the joint turn of vectors and places is kept): three parts of
one sense give light whose winding is minus its sense modulo three; two parts give light of the
same sense with a winding equal to the sense modulo three. -/
theorem patch_three {s s' l : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) :
    (3 ∣ 3 * s - (s' + l) ↔ 3 ∣ l + s') ∧ (s' = s → (3 ∣ 2 * s - (s' + l) ↔ 3 ∣ l - s)) := by
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> constructor <;> omega

/-- Odd kind, labels in half circles, kept modulo `2k`. For `k = 3` the class of `3` is odd and
equal to its reverse. -/
theorem odd_class_three : (6 : ℤ) ∣ 3 - (-3) ∧ ¬ (2 : ℤ) ∣ 3 := by omega

/-- For an even order no class of the odd kind equals its reverse. -/
theorem no_self_reverse_even (k m : ℤ) (hk : 2 ∣ k) (hm : ¬ 2 ∣ m) (hk0 : k ≠ 0) :
    ¬ 2 * k ∣ m - (-m) := by
  rintro ⟨c, hc⟩
  obtain ⟨j, rfl⟩ := hk
  exact hm ⟨j * c, by linarith⟩

/-! ## A rotation combined with a shift in time -/

/-- A pump of two circular parts: `p` units of frequency with the sense `+1` and `q` units with
the sense `-1`. Its lattice in the labels (frequency, turn) is `h ≡ p s (mod p + q)`. -/
theorem bicircular_lattice (p q h s : ℤ) :
    (∃ a b : ℤ, h = a * p + b * q ∧ s = a - b) ↔ p + q ∣ h - p * s := by
  constructor
  · rintro ⟨a, b, rfl, rfl⟩
    exact ⟨b, by ring⟩
  · rintro ⟨c, hc⟩
    exact ⟨s + c, c, by linear_combination hc, by ring⟩

/-- The same pump in a material of order `k`. -/
theorem bicircular_in_material (p q k h s : ℤ) :
    (∃ a b m : ℤ, h = a * p + b * q ∧ s = a - b + k * m) ↔
      (Int.gcd (p + q) (p * k) : ℤ) ∣ h - p * s := by
  rw [← sum_of_lattices]
  constructor
  · rintro ⟨a, b, m, rfl, rfl⟩
    exact ⟨b, -m, by ring⟩
  · rintro ⟨x, y, hxy⟩
    exact ⟨s + x + k * y, x, -y, by linear_combination hxy, by ring⟩

theorem bicircular_cases :
    Int.gcd (1 + 2) (1 * 3) = 3 ∧ Int.gcd (1 + 2) (1 * 6) = 3 ∧ Int.gcd (1 + 2) (1 * 4) = 1 ∧
      Int.gcd (1 + 2) (1 * 2) = 1 ∧ Int.gcd (1 + 3) (1 * 2) = 2 ∧ Int.gcd (1 + 3) (1 * 4) = 4 ∧
      Int.gcd (1 + 3) (1 * 6) = 2 ∧ Int.gcd (1 + 3) (1 * 3) = 1 ∧ Int.gcd (2 + 3) (2 * 5) = 5 := by
  decide

/-! ## A rotation combined with a shift in place -/

/-- Screw axis `k_j`: the material is unchanged by `1/k` of a turn together with `j/k` of its
period. Its lattice in the labels (turn, wave number in units of the period) is
`m + j G ≡ 0 (mod k)`, generated by `(k, 0)` and `(-j, 1)`. -/
theorem screw_lattice (k j m G : ℤ) :
    k ∣ m + j * G ↔ ∃ a b : ℤ, m = a * k + b * (-j) ∧ G = b := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, G, by linear_combination hc, rfl⟩
  · rintro ⟨a, b, rfl, rfl⟩
    exact ⟨a, by ring⟩

/-- The lattice of a screw axis is the image of that of a plain axis under a change of description
of the two cycles of determinant one. -/
theorem screw_is_shear (k j m G : ℤ) :
    k ∣ m + j * G ↔ ∃ m' G' : ℤ, k ∣ m' ∧ m = m' - j * G' ∧ G = G' := by
  constructor
  · intro h
    exact ⟨m + j * G, G, h, by ring, rfl⟩
  · rintro ⟨m', G', h, rfl, rfl⟩
    simpa using h

/-- Screw axis `3_1`, one part in with the sense `s`, one out with the sense `s'`, the material
giving `G` units of wave number. -/
theorem screw_three_one (G : ℤ) {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) :
    3 ∣ (s - s') + 1 * G ↔
      (3 ∣ G ∧ s' = s) ∨ (3 ∣ G - 1 ∧ s = 1 ∧ s' = -1) ∨ (3 ∣ G + 1 ∧ s = -1 ∧ s' = 1) := by
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> omega

/-- The helical structure with a director: lattice generated by `(2, -2)` in (turn, wave number in
units of the pitch). One part in, one out: the sense changes and the wave number changes by two
units of the sign fixed by the sense; or nothing changes. -/
theorem helix_lattice {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) (G : ℤ) :
    (∃ n : ℤ, s - s' = 2 * n ∧ G = -2 * n) ↔
      (s' = s ∧ G = 0) ∨ (s = 1 ∧ s' = -1 ∧ G = -2) ∨ (s = -1 ∧ s' = 1 ∧ G = 2) := by
  constructor
  · rintro ⟨n, h1, h2⟩
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨0, by ring, by ring⟩
    · exact ⟨1, by ring, by ring⟩
    · exact ⟨-1, by ring, by ring⟩

/-! ## A rotation combined with a reflection

Labels `(j, z)`: `j` for the turn about the axis, `z` the number of parts along the axis, which the
reflection in the plane across the axis changes in sign. The operation is `1/k` of a turn with the
reflection; a label is exchanged with the material if `2 j + k z` is a multiple of `2 k`. -/

/-- Even order: the parts across the axis are kept modulo `k`; with one part along the axis the
label changes by `k/2` modulo `k`. -/
theorem rotoreflection_even (k' j z : ℤ) :
    2 * (2 * k') ∣ 2 * j + (2 * k') * z ↔
      (2 ∣ z ∧ 2 * k' ∣ j) ∨ (¬ 2 ∣ z ∧ 2 * k' ∣ j - k') := by
  constructor
  · rintro ⟨c, hc⟩
    rcases Int.emod_two_eq_zero_or_one z with hz | hz
    · left
      refine ⟨Int.dvd_of_emod_eq_zero hz, ?_⟩
      obtain ⟨w, rfl⟩ := Int.dvd_of_emod_eq_zero hz
      exact ⟨c - w, by linarith⟩
    · right
      refine ⟨by omega, ?_⟩
      obtain ⟨w, hw⟩ : ∃ w, z = 2 * w + 1 := ⟨z / 2, by omega⟩
      subst hw
      exact ⟨c - w - 1, by linarith⟩
  · rintro (⟨⟨w, rfl⟩, ⟨c, hc⟩⟩ | ⟨hz, ⟨c, hc⟩⟩)
    · exact ⟨c + w, by linear_combination 2 * hc⟩
    · obtain ⟨w, hw⟩ : ∃ w, z = 2 * w + 1 := ⟨z / 2, by omega⟩
      subst hw
      exact ⟨c + w + 1, by linear_combination 2 * hc⟩

/-- Odd order: the number of parts along the axis is even and the label is kept modulo `k`. -/
theorem rotoreflection_odd (k j z : ℤ) (hk : ¬ 2 ∣ k) :
    2 * k ∣ 2 * j + k * z ↔ 2 ∣ z ∧ k ∣ j := by
  have hc : IsCoprime (2 : ℤ) k := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have : Int.gcd 2 k ∣ 2 := Int.gcd_dvd_natAbs_left 2 k |>.trans (by simp)
    rcases (Nat.dvd_prime Nat.prime_two).1 this with h | h
    · exact h
    · exfalso
      apply hk
      have h2 : ((Int.gcd 2 k : ℕ) : ℤ) ∣ k := Int.gcd_dvd_right 2 k
      rw [h] at h2
      exact_mod_cast h2
  rw [prime_by_prime hc]
  constructor
  · rintro ⟨h2, hk'⟩
    have hz : (2 : ℤ) ∣ k * z := by
      have := (Int.dvd_add_right (Dvd.intro j rfl : (2 : ℤ) ∣ 2 * j)).1 h2
      exact this
    have hj : k ∣ 2 * j := (Int.dvd_add_left (Dvd.intro z rfl : k ∣ k * z)).1 hk'
    exact ⟨(hc.dvd_of_dvd_mul_left hz), hc.symm.dvd_of_dvd_mul_left hj⟩
  · rintro ⟨hz, hj⟩
    exact ⟨dvd_add (Dvd.intro j rfl) (Dvd.dvd.mul_left hz k),
      dvd_add (Dvd.dvd.mul_left hj 2) (Dvd.intro z rfl)⟩

/-! ## The scale -/

/-- Steps of the scale by two and steps by three never meet. -/
theorem two_pow_ne_three_pow (u v : ℕ) (hu : 0 < u) : 2 ^ u ≠ 3 ^ v := by
  intro h
  have h2 : Even (2 ^ u) := (Nat.even_pow.2 ⟨even_two, hu.ne'⟩)
  have h3 : Odd (3 ^ v) := Odd.pow (by decide)
  rw [h] at h2
  exact (Nat.not_even_iff_odd.2 h3) h2

/-- Steps of the scale by two different primes never meet. -/
theorem prime_pow_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (u v : ℕ)
    (hu : 0 < u) : p ^ u ≠ q ^ v := by
  intro h
  have : p ∣ q ^ v := h ▸ dvd_pow_self p hu.ne'
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow this))

/-- A whole scale factor of an integer change of description of two cycles with determinant `1` or
`-1` (trace `t`) is `1` or `-1`: multiplication of the frequency by a whole number greater than one
is not such a change. -/
theorem whole_scale_factor_is_unit (b t : ℤ)
    (h : b * b - t * b + 1 = 0 ∨ b * b - t * b - 1 = 0) : b = 1 ∨ b = -1 := by
  rcases h with h | h
  · exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (t - b) (by linear_combination -h))
  · exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (b - t) (by linear_combination h))

/-- The chain with the two intervals in the golden ratio: the change of description
`(x, y) ↦ (x + y, x)`, of determinant `-1` and trace `1`, is the scale step by the ratio. -/
theorem inflation_golden (τ : ℝ) (h : τ ^ 2 = τ + 1) :
    1 * τ + 1 * 1 = τ * τ ∧ 1 * τ + 0 * 1 = τ * 1 ∧ (1 : ℤ) * 0 - 1 * 1 = -1 := by
  refine ⟨by linear_combination -h, by ring, by norm_num⟩

/-- The chain with the ratio `1 + √2` (`b² = 2b + 1`): the change `(x, y) ↦ (2x + y, x)`. -/
theorem inflation_silver (b : ℝ) (h : b ^ 2 = 2 * b + 1) :
    2 * b + 1 * 1 = b * b ∧ 1 * b + 0 * 1 = b * 1 ∧ (2 : ℤ) * 0 - 1 * 1 = -1 := by
  refine ⟨by linear_combination -h, by ring, by norm_num⟩

/-- Square lattice: the scale step by `√2` with an eighth of a turn, `(x, y) ↦ (x - y, x + y)`,
carries the lattice into the sublattice of the even sums, of index two; two such steps are the
doubling with a quarter turn. -/
theorem half_doubling_square (x y a b : ℤ) :
    ((x - y) - (x + y), (x - y) + (x + y)) = (-(2 * y), 2 * x) ∧
      ((∃ u v : ℤ, a = u - v ∧ b = u + v) ↔ 2 ∣ a + b) := by
  refine ⟨by ext <;> simp <;> ring, ?_⟩
  constructor
  · rintro ⟨u, v, rfl, rfl⟩
    exact ⟨u, by ring⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, b - c, by linarith, by ring⟩

/-- Triangular lattice, coordinates `x + y w` with `w² + w + 1 = 0`: the scale step by `√3` with a
twelfth of a turn, multiplication by `1 - w`, is `(x, y) ↦ (x + y, 2 y - x)`; its image has the
index three; two such steps are the tripling with a turn of the lattice. -/
theorem half_tripling_triangle (x y a b : ℤ) :
    ((x + y) + (2 * y - x), 2 * (2 * y - x) - (x + y)) = (3 * y, 3 * y - 3 * x) ∧
      ((∃ u v : ℤ, a = u + v ∧ b = 2 * v - u) ↔ 3 ∣ a + b) := by
  refine ⟨by ext <;> simp <;> ring, ?_⟩
  constructor
  · rintro ⟨u, v, rfl, rfl⟩
    exact ⟨v, by ring⟩
  · rintro ⟨c, hc⟩
    exact ⟨a - c, c, by ring, by linarith⟩

/-- The step of the triangular lattice is multiplication by `1 - w`. -/
theorem triangle_step_is_mul {R : Type*} [CommRing R] {w : R} (h : w ^ 2 + w + 1 = 0) (x y : R) :
    (1 - w) * (x + y * w) = (x + y) + (2 * y - x) * w := by
  linear_combination (-y) * h

/-- The `h`-th harmonic of a body with the common label `g` has the common label `h g`; at every
prime the losses add. -/
theorem harmonic_losses_add (p h g : ℕ) [Fact p.Prime] (hh : h ≠ 0) (hg : g ≠ 0) :
    multiplicity p (h * g) = multiplicity p h + multiplicity p g :=
  Nat.multiplicity_mul hh hg

/-- A continuous function on the closed scale direction (period one) meets each of its shifts:
if the effective index is a continuous periodic function of the logarithm of the frequency, then for
every shift `c` (the logarithm of the multiple `h`) there is a frequency at which the index of the
multiple equals the index of the pump. -/
theorem mismatch_has_zero (f : ℝ → ℝ) (hf : Continuous f) (hper : Function.Periodic f 1) (c : ℝ) :
    ∃ x, f (x + c) = f x := by
  obtain ⟨xM, -, hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_isMaxOn
    (Set.nonempty_Icc.2 zero_le_one) hf.continuousOn
  obtain ⟨xm, -, hm⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_isMinOn
    (Set.nonempty_Icc.2 zero_le_one) hf.continuousOn
  have hmax : ∀ y, f y ≤ f xM := by
    intro y
    obtain ⟨z, hz, hzy⟩ := hper.exists_mem_Ico₀ zero_lt_one y
    rw [hzy]
    exact hM ⟨hz.1, hz.2.le⟩
  have hmin : ∀ y, f xm ≤ f y := by
    intro y
    obtain ⟨z, hz, hzy⟩ := hper.exists_mem_Ico₀ zero_lt_one y
    rw [hzy]
    exact hm ⟨hz.1, hz.2.le⟩
  let D : ℝ → ℝ := fun x => f (x + c) - f x
  have hD : Continuous D := (hf.comp (continuous_id.add continuous_const)).sub hf
  have h1 : D xM ≤ 0 := sub_nonpos.2 (hmax _)
  have h2 : 0 ≤ D xm := sub_nonneg.2 (hmin _)
  obtain ⟨x, hx⟩ : ∃ x, D x = 0 := by
    have := intermediate_value_univ xM xm hD
    exact this ⟨h1, h2⟩
  exact ⟨x, sub_eq_zero.1 hx⟩

/-! ## Collective states -/

/-- A locked comb with the lines `n₀ + g ℤ`, each of the label one for the turn of the phase: its
lattice in the labels (phase, turn of the ring) is `n ≡ n₀ a (mod g)`. -/
theorem comb_lattice (g n₀ a n : ℤ) :
    (∃ x y : ℤ, a = x ∧ n = x * n₀ + y * g) ↔ g ∣ n - n₀ * a := by
  constructor
  · rintro ⟨x, y, rfl, rfl⟩
    exact ⟨y, by ring⟩
  · rintro ⟨c, hc⟩
    exact ⟨a, c, rfl, by linear_combination hc⟩

/-- A locked comb of `g` pulses in a ring whose structure returns after `1/k` of a turn: a rate that
is a multiple of `g` (the lines) and of `k` (the structure) is a multiple of their least common
multiple; these are the rates of the readings summed round the ring. -/
theorem comb_total_rate (g k x : ℤ) : (g ∣ x ∧ k ∣ x) ↔ (Int.lcm g k : ℤ) ∣ x :=
  ⟨fun h => Int.coe_lcm_dvd h.1 h.2,
    fun h => ⟨dvd_trans (Int.dvd_lcm_left g k) h, dvd_trans (Int.dvd_lcm_right g k) h⟩⟩

/-- A coherent body with the two senses, the labels `(1, 1)` and `(1, -1)` for the turn of the
phase and the turn of the sense: its lattice is that of the even sums, of index two. -/
theorem two_senses_lattice (a b : ℤ) : (∃ x y : ℤ, a = x + y ∧ b = x - y) ↔ 2 ∣ a + b := by
  constructor
  · rintro ⟨x, y, rfl, rfl⟩
    exact ⟨x, by ring⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, a - c, by ring, by linear_combination hc⟩

/-- Light made of pairs: every label is even, and the half circle of the phase acts as the
identity. -/
theorem pair_light_even (n : ℤ) (h : 2 ∣ n) : (-1 : ℤ) ^ n.natAbs = 1 := by
  obtain ⟨c, rfl⟩ := h
  rw [Int.natAbs_mul]
  simp [pow_mul]

/-- Three-fold patches on a lattice with a turn of order `2`, `4` or `6` about the same centre: the
joint order is the greatest common divisor. -/
theorem patches_on_lattices :
    Int.gcd 3 6 = 3 ∧ Int.gcd 3 4 = 1 ∧ Int.gcd 3 2 = 1 ∧ Int.gcd 2 6 = 2 ∧ Int.gcd 4 6 = 2 := by
  decide

end ArithmeticTensor.LightInMaterials
