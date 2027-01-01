import Mathlib.Tactic
import Mathlib.LinearAlgebra.CrossProduct

/-!
# SDGT-EM: the symbol calculus used by the library

Equation numbers marked EM are those of the statement of that branch of the theory.

**How statements about fields are represented.** A field of exponential type,
`f(r, t) = f₀ · exp(k · r + s t)`, has `∇ f = k f` and `∂ₜ f = s f`. Every linear differential
identity of the theory with constant coefficients is therefore a polynomial identity in the
symbols `s` (of `∂ₜ`) and `k` (of `∇`) and the amplitudes. The library proves these identities
over an arbitrary commutative ring `R` (a field where a division occurs). Taking `R = ℂ`,
`s = −i ω`, `k = i k_r` gives the statements for plane waves
`exp(i(k_r · r − ω t))`; `R = ℝ` gives them for real exponentials. Nothing is assumed about a
relation between `s` and `k`, except where a theorem carries one as an explicit hypothesis of a
branch (the free-wave condition; a source mode carried with a rate).

**Linear statements only.** With complex amplitudes the correspondence above holds for the
linear statements (and, the constants being real, passes to the real fields `Re[…]`). Quadratic
quantities (energies, norms, fluxes) are not carried by a single complex mode: `v ⬝ᵥ v` is then a
bilinear square, not a norm, and on a single mode `X ⬝ᵥ Y = 0` identically. Quadratic statements
are therefore stated in this library for independent vectors — the values of the fields at a
point — over the real numbers, not for mode amplitudes.

What this does **not** cover: the passage from single modes to general fields over space
(superposition, integration by parts with boundary terms, Green functions). Those steps are by
hand and are marked so in the papers.

This file: the vector identities used throughout.
-/

open Matrix

namespace SDGTEM

variable {R : Type*} [CommRing R]

/-- `k · (k × a) = 0`: the divergence of a curl vanishes. -/
theorem dot_cross_self_left (k a : Fin 3 → R) : k ⬝ᵥ (k ⨯₃ a) = 0 := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- `k × k = 0`: the curl of a gradient vanishes. -/
theorem cross_self_zero (k : Fin 3 → R) : k ⨯₃ k = 0 := by
  ext i; fin_cases i <;> simp [cross_apply] <;> ring

/-- `k × (k × a) = (k · a) k − (k · k) a`: the symbol of `∇ × ∇ × a = ∇(∇·a) − ∇²a`. -/
theorem cross_cross_self (k a : Fin 3 → R) :
    k ⨯₃ (k ⨯₃ a) = (k ⬝ᵥ a) • k - (k ⬝ᵥ k) • a := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The scalar triple product: `u · (v × w) = (u × v) · w`. -/
theorem dot_cross_assoc (u v w : Fin 3 → R) : u ⬝ᵥ (v ⨯₃ w) = (u ⨯₃ v) ⬝ᵥ w := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

/-- `(u × v) = −(v × u)`. -/
theorem cross_swap_neg (u v : Fin 3 → R) : u ⨯₃ v = -(v ⨯₃ u) := by
  ext i; fin_cases i <;> simp [cross_apply] <;> ring

/-- Lagrange's identity: `|k × a|² = (k·k)(a·a) − (k·a)²`. -/
theorem cross_norm_sq (k a : Fin 3 → R) :
    (k ⨯₃ a) ⬝ᵥ (k ⨯₃ a) = (k ⬝ᵥ k) * (a ⬝ᵥ a) - (k ⬝ᵥ a) ^ 2 := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three]; ring

end SDGTEM
