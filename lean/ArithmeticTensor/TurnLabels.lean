import Mathlib
import ArithmeticTensor.LightSenses

/-!
# Labels of two commuting turns

A part with the labels `(p, q)` of two commuting turns is multiplied by `e^{2πi (p θ₁ + q θ₂)}` under the
turns by `θ₁`, `θ₂` (in full circles). It is unchanged exactly when `p θ₁ + q θ₂` is a whole number.

* `pieces_two` — these turns fall into `g = gcd (p, q)` pieces, the `k`-th being
  `p' θ₁ + q' θ₂ ∈ k / g + ℤ` with `p = g p'`, `q = g q'`.
* `piece_nonempty` — every piece is present.
* `piece_direction`, `piece_closes` — each piece is a closed curve along `(q', -p')`: it winds `q'`
  times in the first turn and `-p'` times in the second.
* `pieces_prime_by_prime` — the number of pieces has at each prime the smaller of the two exponents.
* `up_to_sign` — the turns that leave the part unchanged up to its sign fall into `2 g` pieces.
-/

namespace ArithmeticTensor.TurnLabels

open ArithmeticTensor

variable {p q : ℤ}

theorem gcd_pos' (h : p ≠ 0 ∨ q ≠ 0) : 0 < Int.gcd p q := Int.gcd_pos_iff.mpr h

theorem split_p : ((Int.gcd p q : ℤ)) * (p / (Int.gcd p q : ℤ)) = p :=
  Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)

theorem split_q : ((Int.gcd p q : ℤ)) * (q / (Int.gcd p q : ℤ)) = q :=
  Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)

theorem pieces_two (h : p ≠ 0 ∨ q ≠ 0) (θ₁ θ₂ : ℝ) :
    (∃ m : ℤ, (p : ℝ) * θ₁ + q * θ₂ = m) ↔
      ∃ k : ℕ, k < Int.gcd p q ∧ ∃ j : ℤ,
        ((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) * θ₁ + ((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) * θ₂
          = k / (Int.gcd p q : ℝ) + j := by
  set g := Int.gcd p q with hg
  have hg0 : 0 < g := gcd_pos' h
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0.ne'
  set x : ℝ := ((p / (g : ℤ) : ℤ) : ℝ) * θ₁ + ((q / (g : ℤ) : ℤ) : ℝ) * θ₂ with hx
  have hp : (p : ℝ) = (g : ℝ) * ((p / (g : ℤ) : ℤ) : ℝ) := by
    have := split_p (p := p) (q := q); exact_mod_cast this.symm
  have hq : (q : ℝ) = (g : ℝ) * ((q / (g : ℤ) : ℤ) : ℝ) := by
    have := split_q (p := p) (q := q); exact_mod_cast this.symm
  have e : (p : ℝ) * θ₁ + q * θ₂ = (g : ℝ) * x := by rw [hp, hq, hx]; ring
  rw [e, LightSenses.pieces hg0 x]
  constructor
  · rintro ⟨k, hk, j, hj⟩
    refine ⟨k, hk, j, ?_⟩
    field_simp; linarith
  · rintro ⟨k, hk, j, hj⟩
    refine ⟨k, hk, j, ?_⟩
    rw [hj]; field_simp

theorem piece_nonempty (h : p ≠ 0 ∨ q ≠ 0) (c : ℝ) :
    ∃ θ₁ θ₂ : ℝ, ((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) * θ₁ + ((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) * θ₂
      = c := by
  have hg0 : (0 : ℤ) < Int.gcd p q := by exact_mod_cast gcd_pos' h
  have hb := Int.gcd_eq_gcd_ab p q
  have h1 : (p / (Int.gcd p q : ℤ)) * Int.gcdA p q + (q / (Int.gcd p q : ℤ)) * Int.gcdB p q = 1 := by
    have e : ((Int.gcd p q : ℤ)) * ((p / (Int.gcd p q : ℤ)) * Int.gcdA p q
        + (q / (Int.gcd p q : ℤ)) * Int.gcdB p q) = (Int.gcd p q : ℤ) * 1 := by
      rw [mul_add, ← mul_assoc, ← mul_assoc, split_p, split_q, mul_one]; exact hb.symm
    exact mul_left_cancel₀ hg0.ne' e
  refine ⟨c * Int.gcdA p q, c * Int.gcdB p q, ?_⟩
  have h1R : ((p / (Int.gcd p q : ℤ) : ℤ) : ℝ) * (Int.gcdA p q : ℝ)
      + ((q / (Int.gcd p q : ℤ) : ℤ) : ℝ) * (Int.gcdB p q : ℝ) = 1 := by exact_mod_cast h1
  linear_combination c * h1R

/-- Along the direction `(q', -p')` the value `p' θ₁ + q' θ₂` does not change. -/
theorem piece_direction (p' q' : ℤ) (θ₁ θ₂ s : ℝ) :
    (p' : ℝ) * (θ₁ + s * q') + q' * (θ₂ - s * p') = p' * θ₁ + q' * θ₂ := by ring

/-- After the parameter one both turns have advanced by whole circles: the curve is closed. -/
theorem piece_closes (p' q' : ℤ) (θ₁ θ₂ : ℝ) :
    (∃ a : ℤ, θ₁ + 1 * q' = θ₁ + a) ∧ ∃ b : ℤ, θ₂ - 1 * p' = θ₂ + b :=
  ⟨⟨q', by ring⟩, ⟨-p', by push_cast; ring⟩⟩

theorem pieces_prime_by_prime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (r : ℕ) :
    (Nat.gcd a b).factorization r = min (a.factorization r) (b.factorization r) := by
  rw [Nat.factorization_gcd ha hb]; rfl

/-- Unchanged up to the sign: `2 (p θ₁ + q θ₂)` whole, which is the same statement for the labels
`(2p, 2q)`, of greatest common divisor `2 g`. -/
theorem up_to_sign (p q : ℤ) : Int.gcd (2 * p) (2 * q) = 2 * Int.gcd p q := by
  rw [Int.gcd_mul_left]; rfl

end ArithmeticTensor.TurnLabels
