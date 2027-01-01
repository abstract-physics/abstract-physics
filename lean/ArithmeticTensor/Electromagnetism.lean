import Mathlib

/-!
# Electromagnetism, rotation and cycles

The topical paper on arithmetic tensor geometry, chapter 11.

* `one_rotation_two_fields` — one complex relation is the pair of source-free evolution equations.
* `source_free_from_rotation` — two transverse vectors, one polar and one axial, with an evolution
  that is covariant under turnings and reflection, real, and conserves a positive form: the evolution
  is the quarter turn, with one real coefficient.
* `rate_of_first_degree` — a rate of first degree in the scale is a multiple of the wave number.
* `open_chain_equivalent`, `loop_equivalent_iff`, `loop_equivalent_mod_iff` — couplings on an open chain are all equivalent; on
  a closed one exactly when their sums round the loop agree.
* `ring_wave`, `ring_levels_shift` — the levels on a ring and their period in the enclosed flux.
* `momentum_and_flux_conserved` — the angular momentum lost by the ring is that stored.
* `full_turn_iff_integer_label` — a full turn acts as the identity exactly when the charge is an
  integer multiple of the unit.
* `label_faithful_iff`, `label_no_loss_iff`, `label_generates_iff`, `phases_acting_trivially` — the
  two labels `1` and `-1`.
* `jointly_faithful_iff` — several kinds of matter tell all phases apart exactly when at every prime
  one of them has no loss.
* `flux_period_loss` — the flux period of a carrier reads the sum of its losses.
* `returns_after_det`, `return_multiplicity_dvd`, `returns_at_once_iff` — several cycles.
* `exchange_of_extremes` — the two senses of the cycle of two pairs.
* `neutral_of_lt_unit` — an integer label smaller than the unit is zero.
* `plateau_conductance` — `n` charges in `m` cycles.
-/

namespace ArithmeticTensor.Electromagnetism

open Matrix Complex

/-! ## One rotation -/

theorem one_rotation_two_fields (e b et bt ce cb c : ℝ) :
    I * ((et : ℂ) + I * bt) = c * ((ce : ℂ) + I * cb) ↔ et = c * cb ∧ bt = -(c * ce) := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    simp at hr hi
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    apply Complex.ext <;> simp [h1, h2]

/-- The quarter turn of the plane transverse to the wave vector. -/
def J : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- The turning with cosine `c` and sine `s`. -/
def rot (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), -(s : ℂ); (s : ℂ), (c : ℂ)]

/-- The action on the transverse plane of the half turn about a transverse axis; it carries the wave
vector to its opposite. -/
def flip : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem flip_conj_00 (X : Matrix (Fin 2) (Fin 2) ℂ) : (flip * X * flip) 0 0 = X 0 0 := by
  simp [flip, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem flip_conj_10 (X : Matrix (Fin 2) (Fin 2) ℂ) : (flip * X * flip) 1 0 = -X 1 0 := by
  simp [flip, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem commutes_with_turning {G : Matrix (Fin 2) (Fin 2) ℂ} {c s : ℝ} (hs : s ≠ 0)
    (h : G * rot c s = rot c s * G) : G = G 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + G 1 0 • J := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp [rot, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  have e1 : (s : ℂ) * (G 0 1 + G 1 0) = 0 := by linear_combination h00
  have e2 : (s : ℂ) * (G 1 1 - G 0 0) = 0 := by linear_combination h01
  have f1 := (mul_eq_zero.mp e1).resolve_left hs'
  have f2 := (mul_eq_zero.mp e2).resolve_left hs'
  ext i j; fin_cases i <;> fin_cases j <;> simp [J]
  · linear_combination f1
  · linear_combination f2

/-- The rate of the form `p |e|² + q |b|²` (one half of it) under `e' = A e + B b`, `b' = C e + D b`. -/
def formRate (p q : ℝ) (A B C D : Matrix (Fin 2) (Fin 2) ℂ) (e b : Fin 2 → ℂ) : ℝ :=
  p * (star e ⬝ᵥ (A *ᵥ e + B *ᵥ b)).re + q * (star b ⬝ᵥ (C *ᵥ e + D *ᵥ b)).re

/-- The evolution at one pair of opposite wave vectors. `A, B, C, D` act at `k`, and at `-k` the
operators are, by the half turn about a transverse axis, `flip * X * flip`. The hypotheses: covariance
under one turning about `k`; reflection, with `e` polar and `b` axial; reality of the fields in space;
conservation of a form with positive weights. The conclusion: the evolution is the quarter turn. -/
theorem source_free_from_rotation {A B C D : Matrix (Fin 2) (Fin 2) ℂ} {c s p q : ℝ} (hs : s ≠ 0)
    (hp : 0 < p) (hq : 0 < q)
    (tA : A * rot c s = rot c s * A) (tB : B * rot c s = rot c s * B)
    (tC : C * rot c s = rot c s * C) (tD : D * rot c s = rot c s * D)
    (rA : flip * A * flip = A) (rB : flip * B * flip = -B)
    (rC : flip * C * flip = -C) (rD : flip * D * flip = D)
    (sA : flip * A * flip = A.map star) (sB : flip * B * flip = B.map star)
    (sD : flip * D * flip = D.map star)
    (cons : ∀ e b, formRate p q A B C D e b = 0) :
    A = 0 ∧ D = 0 ∧ ∃ β : ℝ, B = (I * β) • J ∧ C = (-(p / q : ℝ) * (I * β)) • J := by
  have hA := commutes_with_turning hs tA
  have hB := commutes_with_turning hs tB
  have hC := commutes_with_turning hs tC
  have hD := commutes_with_turning hs tD
  -- entries
  have a10 : A 1 0 = 0 := by
    have h := congrFun (congrFun rA 1) 0
    rw [flip_conj_10] at h; linear_combination (-1 / 2) * h
  have d10 : D 1 0 = 0 := by
    have h := congrFun (congrFun rD 1) 0
    rw [flip_conj_10] at h; linear_combination (-1 / 2) * h
  have b00 : B 0 0 = 0 := by
    have h := congrFun (congrFun rB 0) 0
    rw [flip_conj_00, Matrix.neg_apply] at h; linear_combination (1 / 2) * h
  have c00 : C 0 0 = 0 := by
    have h := congrFun (congrFun rC 0) 0
    rw [flip_conj_00, Matrix.neg_apply] at h; linear_combination (1 / 2) * h
  have aim : (A 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun sA 0) 0)
    rw [flip_conj_00, Matrix.map_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have dim : (D 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun sD 0) 0)
    rw [flip_conj_00, Matrix.map_apply, Complex.star_def, Complex.conj_im] at h; linarith
  have bre : (B 1 0).re = 0 := by
    have h := congrArg Complex.re (congrFun (congrFun sB 1) 0)
    rw [flip_conj_10, Matrix.map_apply, Complex.star_def, Complex.conj_re, Complex.neg_re] at h
    linarith
  -- the entry of `B` above the diagonal, from its form
  have b01 : B 0 1 = -B 1 0 := by
    have := congrFun (congrFun hB 0) 1
    simpa [J] using this
  have c01 : C 0 1 = -C 1 0 := by
    have := congrFun (congrFun hC 0) 1
    simpa [J] using this
  -- conservation
  have k1 := cons ![1, 0] 0
  have k2 := cons 0 ![1, 0]
  have k3 := cons ![1, 0] ![0, 1]
  have k4 := cons ![1, 0] ![0, I]
  simp [formRate, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at k1 k2 k3 k4
  have are : (A 0 0).re = 0 := by
    rcases k1 with h | h
    · exact absurd h hp.ne'
    · exact h
  have dre : (D 0 0).re = 0 := by
    rcases k2 with h | h
    · exact absurd h hq.ne'
    · exact h
  have d11 : D 1 1 = D 0 0 := by
    have := congrFun (congrFun hD 1) 1
    simpa [J] using this
  have a00 : A 0 0 = 0 := Complex.ext are aim
  have d00 : D 0 0 = 0 := Complex.ext dre dim
  rw [d11, d00, b01, a00] at k3 k4
  simp at k3 k4
  refine ⟨?_, ?_, (B 1 0).im, ?_, ?_⟩
  · rw [hA, a00, a10]; simp
  · rw [hD, d00, d10]; simp
  · have : B 1 0 = I * ((B 1 0).im : ℂ) := by apply Complex.ext <;> simp [bre]
    rw [← this]; conv_lhs => rw [hB, b00]
    simp
  · have hre : (C 1 0).re = 0 := by
      rw [bre] at k3; simp at k3
      rcases k3 with h | h
      · exact absurd h hq.ne'
      · exact h
    have him : (C 1 0).im = -(p / q) * (B 1 0).im := by
      field_simp; linarith
    have : C 1 0 = -((p / q : ℝ) : ℂ) * (I * ((B 1 0).im : ℂ)) := by
      apply Complex.ext
      · simp [hre]
      · simp [him]
    rw [← Complex.ofReal_neg] at this
    simp only [Complex.ofReal_neg] at this
    rw [← this]; conv_lhs => rw [hC, c00]
    simp

theorem rate_of_first_degree {β : ℝ → ℝ} (h : ∀ r k, 0 < r → β (r * k) = r * β k) {k : ℝ}
    (hk : 0 < k) : β k = β 1 * k := by
  have := h k 1 hk; rw [mul_one] at this; rw [this]; ring

/-! ## Couplings on chains and loops -/

/-- On an open chain any two couplings differ by a change of the phases at the sites. -/
theorem open_chain_equivalent (a a' : ℕ → ℝ) :
    ∃ χ : ℕ → ℝ, ∀ j, a' j = a j + (χ (j + 1) - χ j) := by
  refine ⟨fun j => ∑ i ∈ Finset.range j, (a' i - a i), fun j => ?_⟩
  simp only [Finset.sum_range_succ]; ring

/-- On a loop of `N` links (`N ≥ 1`) they do so with one phase at each site exactly when the sums
round the loop are equal. -/
theorem loop_equivalent_iff (N : ℕ) (a a' : ℕ → ℝ) :
    (∃ χ : ℕ → ℝ, χ N = χ 0 ∧ ∀ j < N, a' j = a j + (χ (j + 1) - χ j)) ↔
      ∑ j ∈ Finset.range N, a' j = ∑ j ∈ Finset.range N, a j := by
  constructor
  · rintro ⟨χ, h0, h⟩
    rw [Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.mp hj), Finset.sum_add_distrib,
      Finset.sum_range_sub, h0]
    ring
  · intro h
    refine ⟨fun j => ∑ i ∈ Finset.range j, (a' i - a i), ?_, fun j _ => ?_⟩
    · simp [Finset.sum_sub_distrib, h]
    · simp only [Finset.sum_range_succ]; ring

/-- The same with phases that close up to whole turns: the sums agree up to whole turns. -/
theorem loop_equivalent_mod_iff (N : ℕ) (a a' : ℕ → ℝ) :
    (∃ χ : ℕ → ℝ, (∃ k : ℤ, χ N = χ 0 + 2 * Real.pi * k) ∧
        ∀ j < N, a' j = a j + (χ (j + 1) - χ j)) ↔
      ∃ k : ℤ, ∑ j ∈ Finset.range N, a' j = ∑ j ∈ Finset.range N, a j + 2 * Real.pi * k := by
  constructor
  · rintro ⟨χ, ⟨k, h0⟩, h⟩
    refine ⟨k, ?_⟩
    rw [Finset.sum_congr rfl fun j hj => h j (Finset.mem_range.mp hj), Finset.sum_add_distrib,
      Finset.sum_range_sub, h0]
    ring
  · rintro ⟨k, h⟩
    refine ⟨fun j => ∑ i ∈ Finset.range j, (a' i - a i), ⟨k, ?_⟩, fun j _ => ?_⟩
    · simp [Finset.sum_sub_distrib, h]
    · simp only [Finset.sum_range_succ]; ring

/-! ## A ring round a flux -/

/-- The wave `exp (i n φ)` on a ring with the coupling `ν`: the reading of the momentum is `n - ν`. -/
theorem ring_wave (n ν φ : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (I * n * x)) (I * n * Complex.exp (I * n * φ)) φ ∧
      -I * (I * n * Complex.exp (I * n * φ)) - ν * Complex.exp (I * n * φ)
        = ((n - ν : ℝ) : ℂ) * Complex.exp (I * n * φ) := by
  constructor
  · have h : HasDerivAt (fun x : ℝ => I * n * (x : ℂ)) (I * n) φ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (I * (n : ℂ))
    simpa [mul_comm] using h.cexp
  · push_cast
    linear_combination (-(n : ℂ) * Complex.exp (I * n * φ)) * I_sq

/-- The set of levels has period one in the coupling. -/
theorem ring_levels_shift (b ν : ℝ) :
    Set.range (fun n : ℤ => b * ((n : ℝ) - (ν + 1)) ^ 2) = Set.range fun n : ℤ => b * ((n : ℝ) - ν) ^ 2 := by
  ext x; constructor
  · rintro ⟨n, rfl⟩; exact ⟨n - 1, by push_cast; ring⟩
  · rintro ⟨n, rfl⟩; exact ⟨n + 1, by push_cast; ring⟩

/-- The torque of the field induced by a changing flux: the sum is constant. -/
theorem momentum_and_flux_conserved {L Φ : ℝ → ℝ} {q : ℝ} (hΦ : Differentiable ℝ Φ)
    (h : ∀ t, HasDerivAt L (-(q / (2 * Real.pi)) * deriv Φ t) t) (t t' : ℝ) :
    L t + q / (2 * Real.pi) * Φ t = L t' + q / (2 * Real.pi) * Φ t' := by
  have hd : ∀ x, HasDerivAt (fun x => L x + q / (2 * Real.pi) * Φ x) 0 x := fun x => by
    refine ((h x).add ((hΦ x).hasDerivAt.const_mul (q / (2 * Real.pi)))).congr_deriv ?_
    ring
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t t'

/-- At one point, for fields symmetric about an axis: `r` the distance from the axis, `A` the component of
the potential round the axis with derivatives `Ar`, `Az`; the density of the angular momentum is minus
the field `E` along the gradient of the flux function `r A`. -/
theorem axial_momentum_density {r A Ar Az Er Ez Br Bz : ℝ} (hr : r ≠ 0) (h1 : Br = -Az)
    (h2 : Bz = (A + r * Ar) / r) : r * (Ez * Br - Er * Bz) = -(Er * (A + r * Ar) + Ez * (r * Az)) := by
  rw [h1, h2]; field_simp; ring

/-! ## Charge as the label of a cycle -/

theorem full_turn_iff_integer_label {q u : ℝ} (hu : u ≠ 0) :
    Complex.exp (2 * Real.pi * I * (q / u : ℝ)) = 1 ↔ ∃ n : ℤ, q = n * u := by
  rw [Complex.exp_eq_one_iff]
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h1 : ((q / u : ℝ) : ℂ) = n := mul_left_cancel₀ h2 (by rw [hn]; ring)
    have h3 : q / u = n := by exact_mod_cast h1
    field_simp at h3; linarith
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    rw [mul_div_assoc, div_self hu]; push_cast; ring

/-- A label is a generator of all labels exactly for `1` and `-1`. -/
theorem label_generates_iff (n : ℤ) : (∀ m : ℤ, ∃ k : ℤ, m = k * n) ↔ n = 1 ∨ n = -1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h 1
    exact Int.isUnit_iff.mp (IsUnit.of_mul_eq_one_right k hk.symm)
  · rintro (rfl | rfl) m
    · exact ⟨m, by ring⟩
    · exact ⟨-m, by ring⟩

/-- The number of phases that act as the identity on the label `n` is `n`. -/
theorem phases_acting_trivially (n : ℕ) [NeZero n] : Nat.card (rootsOfUnity n ℂ) = n :=
  Complex.card_rootsOfUnity n

/-- The action of the phases with label `n` tells all phases apart exactly for `1` and `-1`. -/
theorem label_faithful_iff (n : ℤ) : (∀ z : ℂˣ, z ^ n = 1 → z = 1) ↔ n = 1 ∨ n = -1 := by
  constructor
  · intro h
    have hn : n ≠ 0 := by
      rintro rfl
      have := h (-1) (by simp)
      have h2 := congrArg (fun z : ℂˣ => (z : ℂ).re) this
      norm_num at h2
    have hN : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
    have hs : ∀ z : rootsOfUnity n.natAbs ℂ, z = 1 := by
      rintro ⟨z, hz⟩
      apply Subtype.ext
      apply h z
      have hz := (_root_.mem_rootsOfUnity _ _).mp hz
      rcases Int.natAbs_eq n with e | e
      · rw [e, zpow_natCast, hz]
      · rw [e, _root_.zpow_neg, zpow_natCast, hz, inv_one]
    have hc := Complex.card_rootsOfUnity n.natAbs
    have : Nat.card (rootsOfUnity n.natAbs ℂ) = 1 := by
      haveI : Unique (rootsOfUnity n.natAbs ℂ) := ⟨⟨1⟩, hs⟩
      exact Nat.card_unique
    rw [this] at hc
    exact Int.natAbs_eq_iff.mp hc.symm
  · rintro (rfl | rfl) z hz
    · simpa using hz
    · simpa using hz

/-- A non-zero label has no loss at any prime exactly for `1` and `-1`. -/
theorem label_no_loss_iff {n : ℤ} (hn : n ≠ 0) :
    (∀ p : ℕ, p.Prime → padicValInt p n = 0) ↔ n = 1 ∨ n = -1 := by
  constructor
  · intro h
    have h1 : n.natAbs = 1 := by
      by_contra hne
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
      have hv := h p hp
      unfold padicValInt at hv
      have := Fact.mk hp
      have := one_le_padicValNat_of_dvd (Int.natAbs_ne_zero.mpr hn) hd
      omega
    exact Int.natAbs_eq_iff.mp h1
  · rintro (rfl | rfl) p _ <;> simp [padicValInt]

/-- A sum of charges that is an integer multiple of the unit and smaller than it is zero. -/
theorem neutral_of_lt_unit {n : ℤ} {u : ℝ} (hu : 0 < u) (h : |(n : ℝ) * u| < u) : (n : ℝ) * u = 0 := by
  rw [abs_mul, abs_of_pos hu] at h
  have h1 : |(n : ℝ)| < 1 := by
    by_contra hc; push_neg at hc; nlinarith
  have h2 : |n| < 1 := by exact_mod_cast h1
  rw [Int.abs_lt_one_iff.mp h2]; simp

/-- `n` charges `e` that cross while the flux grows by `m` units `h / e` in the time `τ`: the ratio of
the mean current to the voltage. -/
theorem plateau_conductance {e h τ : ℝ} {n m : ℕ} (he : e ≠ 0) (hh : h ≠ 0) (hτ : τ ≠ 0) (hm : m ≠ 0) :
    (n * e / τ) / (m * (h / e) / τ) = (n / m : ℝ) * (e ^ 2 / h) := by
  have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  field_simp

/-! ## Several kinds of matter, prime by prime -/

/-- A phase acts as the identity on all labels exactly when it does so on their greatest common
divisor. -/
theorem trivial_on_all_iff {ι : Type*} (s : Finset ι) (n : ι → ℤ) (z : ℂˣ) :
    (∀ i ∈ s, z ^ n i = 1) ↔ z ^ s.gcd n = 1 := by
  simp only [← orderOf_dvd_iff_zpow_eq_one]
  exact Finset.dvd_gcd_iff.symm

/-- Several kinds of matter tell all phases apart exactly when at every prime at least one of them has
no loss. -/
theorem jointly_faithful_iff {ι : Type*} (s : Finset ι) (n : ι → ℤ) :
    (∀ z : ℂˣ, (∀ i ∈ s, z ^ n i = 1) → z = 1) ↔
      ∀ p : ℕ, p.Prime → ∃ i ∈ s, ¬ (p : ℤ) ∣ n i := by
  simp only [trivial_on_all_iff]
  rw [label_faithful_iff]
  constructor
  · intro h p hp
    by_contra hc
    push_neg at hc
    have hd : (p : ℤ) ∣ s.gcd n := Finset.dvd_gcd hc
    have h1 : (p : ℤ) ∣ 1 := by
      rcases h with h | h
      · rwa [h] at hd
      · rw [h] at hd; exact (dvd_neg.mp hd)
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
  · intro h
    apply Int.natAbs_eq_iff.mp
    by_contra hne
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
    obtain ⟨i, hi, hni⟩ := h p hp
    exact hni ((Int.natCast_dvd.mpr hd).trans (Finset.gcd_dvd hi))

/-- The flux period of a carrier with label `n` is the period of the unit divided by `n`; the logarithm
of the ratio is the sum over the primes of the losses at scale one. -/
theorem flux_period_loss {n : ℕ} (hn : n ≠ 0) {P : ℝ} (hP : 0 < P) :
    Real.log (P / (P / n)) = n.factorization.sum fun p v => (v : ℝ) * Real.log p := by
  rw [div_div_cancel₀ hP.ne', ← Nat.cast_id n, Nat.cast_id]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.cast_prod, Real.log_prod]
  · exact Finset.sum_congr rfl fun p _ => by rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have := (Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hp)).ne_zero
    positivity

/-! ## Several cycles -/

section Cycles

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With `|det K|` periods of the flux the counts are integers. -/
theorem returns_after_det (K : Matrix ι ι ℤ) (t : ι → ℤ) : ∃ N : ι → ℤ, K *ᵥ N = K.det • t :=
  ⟨K.adjugate *ᵥ t, by rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]⟩

/-- The least positive number of periods after which the counts are integers divides the
determinant. -/
theorem return_multiplicity_dvd (K : Matrix ι ι ℤ) (t : ι → ℤ) (m : ℕ) (hm : 0 < m)
    (h : ∃ N : ι → ℤ, K *ᵥ N = (m : ℤ) • t)
    (hmin : ∀ k : ℕ, 0 < k → k < m → ¬ ∃ N : ι → ℤ, K *ᵥ N = (k : ℤ) • t) : (m : ℤ) ∣ K.det := by
  obtain ⟨N, hN⟩ := h
  obtain ⟨M, hM⟩ := returns_after_det K t
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h0 := Int.emod_nonneg K.det hm'.ne'
  have h1 := Int.emod_lt_of_pos K.det hm'
  rcases h0.eq_or_lt with e | e
  · exact Int.dvd_of_emod_eq_zero e.symm
  · exfalso
    refine hmin (K.det % m).toNat (by omega) (by omega) ⟨M - (K.det / m) • N, ?_⟩
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hM, hN, Int.toNat_of_nonneg h0, smul_smul, ← sub_smul]
    congr 1
    have := Int.emod_add_mul_ediv K.det m
    linarith

/-- Every coupling to the flux returns after one period exactly when the determinant is `1` or
`-1`. -/
theorem returns_at_once_iff (K : Matrix ι ι ℤ) :
    (∀ t : ι → ℤ, ∃ N : ι → ℤ, K *ᵥ N = t) ↔ K.det = 1 ∨ K.det = -1 := by
  rw [← Int.isUnit_iff, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · intro h
    obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h
    exact IsUnit.of_mul_eq_one B hB
  · intro h t
    obtain ⟨u, rfl⟩ := h
    exact ⟨(↑u⁻¹ : Matrix ι ι ℤ) *ᵥ t, by rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]⟩

end Cycles

open TensorProduct in
/-- Exchange of one pair of extremes reverses the cycle of the two pairs; exchange of both restores
it. -/
theorem exchange_of_extremes {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℤ V] [Module ℤ W]
    (a b : V) (x y : W) :
    (b - a) ⊗ₜ[ℤ] (x - y) = -((a - b) ⊗ₜ[ℤ] (x - y)) ∧
      (b - a) ⊗ₜ[ℤ] (y - x) = (a - b) ⊗ₜ[ℤ] (x - y) := by
  constructor
  · rw [← TensorProduct.neg_tmul, neg_sub]
  · rw [← neg_sub a b, ← neg_sub x y, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

end ArithmeticTensor.Electromagnetism
