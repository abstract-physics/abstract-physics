import SDGTQM.Wave.Functional

/-!
# SDGT-QM: the amplitude–phase equations (QM (34)–(35))

`ψ = R e^{iS/a}`. With QM (34) (product and chain rules, by hand), the wave equation divided
by the phase factor has the real and imaginary parts

  `−R ∂ₜS = −b (∇²R − R|∇S|²/a²) + V R`,   `a ∂ₜR = −b ((2/a) ∇R·∇S + (R/a) ∇²S)`.

Proved here, in the values at a point (`gS2 = |∇S|²`, `gRgS = ∇R·∇S`): with `b = a²/(2m)` and
`R ≠ 0` these are exactly QM (35),

  `∂ₜS + |∇S|²/(2m) + V − (a²/(2m)) ∇²R/R = 0`,   `∂ₜR² + ∇·(R² ∇S/m) = 0`.
-/

namespace SDGTQM

/-- The real and imaginary parts of `i a (∂ₜR + i R ∂ₜS/a)` and of
`−b[∇²R + (2i/a)∇R·∇S + (iR/a)∇²S − c] + V R`, where `c` is the value of `R|∇S|²/a²`:
QM (34) inserted in QM (12). -/
theorem amplitude_phase_parts (a b V R St Rt lR gRgS lS c : ℝ) (ha : a ≠ 0) :
    Complex.I * a * ((Rt : ℂ) + Complex.I * R * St / a)
        = -(b : ℂ) * ((lR : ℂ) + 2 * Complex.I / a * gRgS + Complex.I * R / a * lS - c) + V * R
      ↔ (-(R * St) = -b * (lR - c) + V * R
          ∧ a * Rt = -b * (2 / a * gRgS + R / a * lS)) := by
  rw [Complex.ext_iff]
  simp
  intro _
  have h : a * (R * St / a) = R * St := by field_simp
  rw [h]

/-- **QM (35), first:** the real part is the Hamilton–Jacobi equation with the
amplitude-gradient term, for `b = a²/(2m)` and `R ≠ 0`. -/
theorem hamilton_jacobi_form (a m V R St lR gS2 : ℝ) (ha : a ≠ 0) (hm : m ≠ 0) (hR : R ≠ 0) :
    -(R * St) = -(a ^ 2 / (2 * m)) * (lR - R * gS2 / a ^ 2) + V * R
      ↔ St + gS2 / (2 * m) + V - a ^ 2 / (2 * m) * (lR / R) = 0 := by
  constructor
  · intro h; field_simp at h ⊢; nlinarith [h]
  · intro h; field_simp at h ⊢; nlinarith [h]

/-- **QM (35), second:** the imaginary part is the transport of `R²`:
`2R ∂ₜR + (2R ∇R·∇S + R² ∇²S)/m = 0`, for `b = a²/(2m)`. -/
theorem transport_form (a m R Rt gRgS lS : ℝ) (ha : a ≠ 0) (hm : m ≠ 0) (hR : R ≠ 0) :
    a * Rt = -(a ^ 2 / (2 * m)) * (2 / a * gRgS + R / a * lS)
      ↔ 2 * R * Rt + (2 * R * gRgS + R ^ 2 * lS) / m = 0 := by
  constructor
  · intro h; field_simp at h ⊢; linear_combination R * h
  · intro h
    field_simp at h ⊢
    have h2 : R * (2 * m * Rt + (2 * gRgS + R * lS)) = 0 := by nlinarith [h]
    rcases mul_eq_zero.mp h2 with h0 | h0
    · exact absurd h0 hR
    · nlinarith [h0]

end SDGTQM
