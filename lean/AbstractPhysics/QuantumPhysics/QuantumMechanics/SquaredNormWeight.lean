import Mathlib.Tactic
import Mathlib.Data.Real.Archimedean

/-!
# Squared norm weight

Node of the theory: `QuantumPhysics.QuantumMechanics`.
-/

namespace AbstractPhysics.QuantumPhysics.QuantumMechanics

section

/-- An additive non-negative function on the non-negative reals is monotone there. -/
theorem weight_monotone (f : ℝ → ℝ) (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y)
    (hpos : ∀ x, 0 ≤ x → 0 ≤ f x) (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : f x ≤ f y := by
  have h := hadd x (y - x) hx (by linarith)
  have h2 := hpos (y - x) (by linarith)
  rw [show x + (y - x) = y by ring] at h
  linarith

/-- `f(n x) = n f(x)` for natural `n` and `x ≥ 0`. -/
theorem weight_nat_mul (f : ℝ → ℝ) (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y)
    (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : f (n * x) = n * f x := by
  have h0 : f 0 = 0 := by
    have := hadd 0 0 le_rfl le_rfl
    simp at this; linarith
  induction n with
  | zero => simp [h0]
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k * x := by positivity
    have := hadd (k * x) x hk hx
    push_cast
    rw [show ((k : ℝ) + 1) * x = k * x + x by ring, this, ih]; ring

/-- `f(q) = q` for non-negative rational `q = p/n`. -/
theorem weight_rat (f : ℝ → ℝ) (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y)
    (h1 : f 1 = 1) (p n : ℕ) (hn : 0 < n) : f ((p : ℝ) / n) = (p : ℝ) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp : f (p : ℝ) = p := by
    have := weight_nat_mul f hadd p 1 zero_le_one
    simpa [h1] using this
  have hq : f ((n : ℝ) * ((p : ℝ) / n)) = n * f ((p : ℝ) / n) :=
    weight_nat_mul f hadd n ((p : ℝ) / n) (by positivity)
  rw [show (n : ℝ) * ((p : ℝ) / n) = p by field_simp, hp] at hq
  field_simp; linarith

/-- **QM (65)–(66):** the normalized additive non-negative weight is the identity:
`f(x) = x` for `x ≥ 0`. -/
theorem weight_is_squared_norm (f : ℝ → ℝ)
    (hadd : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y)
    (hpos : ∀ x, 0 ≤ x → 0 ≤ f x) (h1 : f 1 = 1) (x : ℝ) (hx : 0 ≤ x) : f x = x := by
  have hrat : ∀ q : ℚ, 0 ≤ q → f (q : ℝ) = q := by
    intro q hq
    have hnum : (0 : ℤ) ≤ q.num := Rat.num_nonneg.mpr hq
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le hnum
    have hqr : (q : ℝ) = (p : ℝ) / (q.den : ℝ) := by
      have := Rat.cast_def (K := ℝ) q
      rw [this, hp]; push_cast; ring
    rw [hqr]; exact weight_rat f hadd h1 p q.den q.den_pos
  apply le_antisymm
  · by_contra h
    push_neg at h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hq0 : (0 : ℝ) ≤ q := le_trans hx hq1.le
    have hmono := weight_monotone f hadd hpos x q hx hq1.le
    rw [hrat q (by exact_mod_cast hq0)] at hmono
    linarith
  · by_contra h
    push_neg at h
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
    have hq0 : (0 : ℝ) ≤ q := le_trans (hpos x hx) hq1.le
    have hmono := weight_monotone f hadd hpos q x hq0 hq2.le
    rw [hrat q (by exact_mod_cast hq0)] at hmono
    linarith

end

end AbstractPhysics.QuantumPhysics.QuantumMechanics
