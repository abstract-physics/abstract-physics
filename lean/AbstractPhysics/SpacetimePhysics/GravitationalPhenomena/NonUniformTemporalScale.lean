import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-!
# Non uniform temporal scale

Node of the theory: `SpacetimePhysics.GravitationalPhenomena`.
-/

namespace AbstractPhysics.SpacetimePhysics.GravitationalPhenomena

section

/-- **The energy `N ε` is conserved** when `N` does not depend on the moment: its rate of
change along the motion, `∂N·ẋ · ε + N · (∂ε/∂p)·ṗ`, vanishes. -/
theorem energy_conserved (N dN c2 p e : ℝ) (he : e ≠ 0) :
    dN * (N * c2 * p / e) * e + N * (c2 * p / e) * (-(e * dN)) = 0 := by
  field_simp
  ring

/-- **Acceleration of a body at rest**: `ẍ = −c2 N ∂N`, whatever its rest energy. -/
theorem acceleration_at_rest (N c2 e0 dN : ℝ) (he : e0 ≠ 0) :
    N * c2 * (-(e0 * dN)) / e0 = -(c2 * N * dN) := by
  field_simp

/-- **Acceleration of a body in motion, in any number of dimensions.** With the velocity
`vᵢ = N c2 pᵢ / ε` and `S = ∇N · p`:
`v̇ᵢ = −c2 N ∂ᵢN + 2 vᵢ (v · ∇N) / N`.
The left side is the rate of change of `N c2 pᵢ / ε` along the motion, computed from the
canonical equations. -/
theorem acceleration_in_motion (N c2 e pi dNi S : ℝ) (he : e ≠ 0) (hN : N ≠ 0) :
    (N * c2 * S / e) * (c2 * pi / e)
        + N * c2 * ((-(e * dNi)) / e - pi * (-(c2 * S)) / e ^ 2)
      = -(c2 * N * dNi) + 2 * (N * c2 * pi / e) * (N * c2 * S / e) / N := by
  field_simp
  ring

/-- **Free fall is the same for all bodies.** Two bodies with different rest energies (hence
different `ε`, momenta and `S`) that have the same velocity at the same place
(`N c2 pᵢ/ε` and `N c2 S/ε` equal) have the same acceleration, as computed from the canonical
equations of each. -/
theorem free_fall_universal (N c2 dNi e pi S e' pi' S' : ℝ) (he : e ≠ 0) (he' : e' ≠ 0)
    (hN : N ≠ 0) (hv : N * c2 * pi / e = N * c2 * pi' / e')
    (hw : N * c2 * S / e = N * c2 * S' / e') :
    (N * c2 * S / e) * (c2 * pi / e)
        + N * c2 * ((-(e * dNi)) / e - pi * (-(c2 * S)) / e ^ 2)
      = (N * c2 * S' / e') * (c2 * pi' / e')
        + N * c2 * ((-(e' * dNi)) / e' - pi' * (-(c2 * S')) / e' ^ 2) := by
  rw [acceleration_in_motion N c2 e pi dNi S he hN,
    acceleration_in_motion N c2 e' pi' dNi S' he' hN, hv, hw]

/-- **Rates of clocks at different places.** A state of conserved energy `E` has, at a place
where the temporal scale is `N`, the local energy `E / N`. Its local energies at two places are
in the inverse ratio of the temporal scales. -/
theorem local_energy_ratio (E N1 N2 : ℝ) (h1 : N1 ≠ 0) (h2 : N2 ≠ 0) (hE : E ≠ 0) :
    (E / N1) / (E / N2) = N2 / N1 := by
  field_simp

/-- **The temporal deformation gradient of the theory's model is the reciprocal of the temporal
scale**: with local energy `ε = E / N` and the energy `E` referred to a place where `N = 1`,
`J = ε / E = 1 / N`. -/
theorem gradient_is_reciprocal_scale (E N : ℝ) (hN : N ≠ 0) (hE : E ≠ 0) :
    (E / N) / E = 1 / N := by
  field_simp

/-- **One formula for the rate of a clock, in motion and at any place.** A clock that is a bound
structure with rest energy `ε₀`, at a place where the temporal scale is `N`, with local energy
`ε`: its processes are slowed by `ε/ε₀` by its motion (`SDGT.Special.temporal_law`) and its
local time advances by `N` per unit of the time label. Its rate is `N ε₀ / ε`. In terms of the
conserved energy `E = N ε` this is `N² ε₀ / E`. -/
theorem clock_rate_general (N e e0 E : ℝ) (hN : N ≠ 0) (he : e ≠ 0) (hE : E = N * e) :
    N * (e0 / e) = N ^ 2 * e0 / E := by
  rw [hE]; field_simp

/-- **The general temporal deformation gradient** (the function `F(G)` of the theory's note z5b,
section 10.1): `J = E / (N² ε₀)`. For a clock at rest far away (`N = 1`, `E = ε₀`) it is `1`;
for motion where `N = 1` it is `E/ε₀`; for a clock at rest where the scale is `N` (`E = N ε₀`)
it is `1/N`. -/
theorem gradient_general (N e0 E : ℝ) (hN : N ≠ 0) (he0 : e0 ≠ 0) :
    (E / (1 ^ 2 * e0) = E / e0) ∧ ((N * e0) / (N ^ 2 * e0) = 1 / N)
      ∧ (e0 / (1 ^ 2 * e0) = 1) := by
  refine ⟨by ring, ?_, ?_⟩
  · field_simp
  · field_simp

/-- **The limit of Newton's theory.** With the temporal scale `N = 1 + Φ / c2` (so that
`∂N = ∂Φ / c2`), a body at rest has the acceleration `−(1 + Φ/c2) ∂Φ`: to first order `−∂Φ`,
the acceleration in a potential `Φ`, the same for all bodies. -/
theorem newtonian_limit (c2 Phi dPhi : ℝ) (hc : c2 ≠ 0) :
    -(c2 * (1 + Phi / c2) * (dPhi / c2)) = -((1 + Phi / c2) * dPhi) := by
  field_simp

/-- **The locally measured speed of propagation is `c` everywhere.** The speed in labels is
`∂E/∂p = N c / a`; a local rod measures `a dx` and a local clock `N dt`. -/
theorem local_speed (N a c : ℝ) (hN : N ≠ 0) (ha : a ≠ 0) : a * (N * c / a) / N = c := by
  field_simp

/-- **What bends a propagating state.** The rate of change of its momentum,
`−∂ₓ(N c p / a) = −c p (∂N / a − N ∂a / a²)`, is `−E (∂N/N − ∂a/a)`: it is governed by the
gradient of `ln (N / a)`. -/
theorem bending_rate (N a c p dN da : ℝ) (hN : N ≠ 0) (ha : a ≠ 0) :
    c * p * (dN / a - N * da / a ^ 2) = N * c * p / a * (dN / N - da / a) := by
  field_simp

/-- **Temporal scale alone, or temporal and spatial scales together.** If only the temporal
scale varies (`N = 1 + φ`, `a = 1`) the bending is governed by `∂φ / (1 + φ)`. If the spatial
scale varies oppositely (`a = 1 − φ`), it is governed by
`∂φ/(1 + φ) + ∂φ/(1 − φ) = 2 ∂φ / (1 − φ²)`: twice as much to first order. -/
theorem bending_with_spatial_scale (phi dphi : ℝ) (h1 : 1 + phi ≠ 0) (h2 : 1 - phi ≠ 0) :
    dphi / (1 + phi) - (-dphi) / (1 - phi) = 2 * dphi / (1 - phi ^ 2) := by
  have h3 : 1 - phi ^ 2 ≠ 0 := by
    have : 1 - phi ^ 2 = (1 + phi) * (1 - phi) := by ring
    rw [this]; exact mul_ne_zero h1 h2
  field_simp
  ring

end

end AbstractPhysics.SpacetimePhysics.GravitationalPhenomena
