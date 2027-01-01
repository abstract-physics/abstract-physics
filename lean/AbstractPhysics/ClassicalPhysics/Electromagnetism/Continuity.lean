import Mathlib

/-!
# Continuity

Node of the theory: `ClassicalPhysics.Electromagnetism`.
-/

namespace AbstractPhysics.ClassicalPhysics.Electromagnetism

section

open Matrix Finset

open scoped ComplexOrder MatrixOrder

/-- II.06.T01, a chain of cells. If the content of cell `i` changes at the rate `J i − J (i+1)` (what
enters less what leaves), the content of the first `n` cells changes at the rate `J 0 − J n`: the flux
through the two ends. -/
theorem chain_continuity (n : ℕ) (ρ : ℕ → ℝ → ℝ) (J : ℕ → ℝ) (t : ℝ)
    (h : ∀ i ∈ range n, HasDerivAt (ρ i) (-(J (i + 1) - J i)) t) :
    HasDerivAt (fun s => ∑ i ∈ range n, ρ i s) (J 0 - J n) t := by
  have hs := HasDerivAt.fun_sum h
  convert hs using 1
  rw [Finset.sum_neg_distrib, Finset.sum_range_sub]
  ring

/-- II.06.T01, an interval of the line. If the field `E` has the density `ρ` as its derivative along the
line (continuous in the place) and `−J` as its rate at the two ends, the content of the interval changes
at the rate `J a − J b`. No interchange of derivatives is used. -/
theorem interval_continuity (E ρ : ℝ → ℝ → ℝ) (Ja Jb a b t : ℝ)
    (hx : ∀ s x, HasDerivAt (fun x => E x s) (ρ x s) x) (hρ : ∀ s, Continuous (fun x => ρ x s))
    (hta : HasDerivAt (E a) (-Ja) t) (htb : HasDerivAt (E b) (-Jb) t) :
    HasDerivAt (fun s => ∫ x in a..b, ρ x s) (Ja - Jb) t := by
  have e : (fun s => ∫ x in a..b, ρ x s) = fun s => E b s - E a s := by
    funext s
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hx s x)
      ((hρ s).intervalIntegrable a b)
  rw [e]
  have h := htb.sub hta
  convert h using 1
  ring

end

end AbstractPhysics.ClassicalPhysics.Electromagnetism
