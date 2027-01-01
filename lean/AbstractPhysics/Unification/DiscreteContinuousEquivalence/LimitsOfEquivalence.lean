import Mathlib

/-!
# Limits of equivalence

Node of the theory: `Unification.DiscreteContinuousEquivalence`.
-/

namespace AbstractPhysics.Unification.DiscreteContinuousEquivalence

section

set_option linter.style.header false

universe u v w

/-- DC VII.3: `x ↦ x³` on the unit interval has no lower Lipschitz bound: no `c > 0` with
`c |x − y| ≤ |x³ − y³|` for all `x, y` of the interval. -/
theorem cube_not_bilipschitz :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      c * |x - y| ≤ |x ^ 3 - y ^ 3| := by
  rintro ⟨c, hc, h⟩
  set x : ℝ := min 1 c / 2 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 / 2 := by
    have := min_le_left (1 : ℝ) c
    linarith
  have hxc : x ≤ c / 2 := by
    have := min_le_right (1 : ℝ) c
    linarith
  have := h x ⟨hx0.le, by linarith⟩ 0 ⟨le_rfl, zero_le_one⟩
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  rw [abs_of_pos hx0, abs_of_pos (by positivity)] at this
  nlinarith [mul_pos hx0 hx0]

/-- DC VII.1, limits of finite checks: two pairs of fair bits, `(B, B)` and `(B, 1 − B)`, have
the same laws of each coordinate and different joint laws. -/
theorem equal_marginals_not_joint :
    let p : Bool × Bool → ℚ := fun x => if x.1 = x.2 then 1 / 2 else 0
    let q : Bool × Bool → ℚ := fun x => if x.1 = x.2 then 0 else 1 / 2
    (∀ b, ∑ y, p (b, y) = ∑ y, q (b, y)) ∧ (∀ b, ∑ x, p (x, b) = ∑ x, q (x, b)) ∧ p ≠ q := by
  refine ⟨?_, ?_, ?_⟩
  · intro b; cases b <;> simp
  · intro b; cases b <;> simp
  · intro h
    have := congrFun h (true, true)
    simp at this

end

end AbstractPhysics.Unification.DiscreteContinuousEquivalence
