import SDGTQM.Wave.Functional

/-!
# SDGT-QM: the canonical commutation relations (QM (26)–(27))

`x̂ψ = xψ`, `p̂ψ = −i a ∂ψ`. With the product rule `∂_j(x_i ψ) = δ_ij ψ + x_i ∂_jψ` (by hand),
the commutator at a point, in the values `f` of `ψ` and `f'` of `∂_jψ`:

  `x_i (−i a f') − (−i a)(δ_ij f + x_i f') = i a δ_ij f`.

The theory: "the algebra is a differential identity, not an independent
canonical-quantization axiom." Domains (a common invariant domain) are by hand.
-/

namespace SDGTQM

/-- **QM (27):** `[x̂_i, p̂_j] ψ = i a δ_ij ψ`, in the values at a point (`d = δ_ij`). -/
theorem canonical_commutator (a x d : ℝ) (f f' : ℂ) :
    (x : ℂ) * (-Complex.I * a * f') - (-Complex.I * a) * (d * f + x * f')
      = Complex.I * a * d * f := by
  ring

/-- QM (27): `[x̂_i, x̂_j] = 0` and `[p̂_i, p̂_j] = 0` (the second from the symmetry of second
derivatives, `fij = fji`). -/
theorem commuting_pairs (a xi xj : ℝ) (f fij fji : ℂ) (h : fij = fji) :
    (xi : ℂ) * (xj * f) - xj * (xi * f) = 0
      ∧ (-Complex.I * a) * ((-Complex.I * a) * fij)
          - (-Complex.I * a) * ((-Complex.I * a) * fji) = 0 := by
  constructor
  · ring
  · rw [h]; ring

end SDGTQM
