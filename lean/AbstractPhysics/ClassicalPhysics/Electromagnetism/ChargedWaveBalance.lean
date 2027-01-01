import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic
import Mathlib.Data.Complex.Basic

/-!
# Charged wave balance

Node of the theory: `ClassicalPhysics.Electromagnetism`.
-/

namespace AbstractPhysics.ClassicalPhysics.Electromagnetism

section

open Complex

/-- **The balance of number of the charged wave at a point** (QM (50) with the remainder `W`). -/
theorem wave_number_balance (a b V0 : ℝ) (p T dd : ℂ) (ha : a ≠ 0) :
    2 * (starRingEnd ℂ p * T).re + 2 * b / a * (starRingEnd ℂ p * dd).im
      = 2 / a * (starRingEnd ℂ p * (I * a * T + b * dd - V0 * p)).im := by
  simp only [mul_re, mul_im, conj_re, conj_im, add_re, add_im, sub_re, sub_im, I_re, I_im,
    ofReal_re, ofReal_im]
  field_simp
  ring

/-- **The balance of energy of the charged wave at a point.** -/
theorem wave_energy_balance (a b q V0 V0t : ℝ) (p T dd : ℂ) (d dT Td : Fin 3 → ℂ)
    (E : Fin 3 → ℝ) (ha : a ≠ 0)
    (hcomm : ∀ j, Td j = dT j + I * (q / a) * E j * p) :
    (2 * b * ∑ j, (starRingEnd ℂ (Td j) * d j).re + V0 * (2 * (starRingEnd ℂ p * T).re)
        + normSq p * V0t)
      + (-(2 * b) * ∑ j, (starRingEnd ℂ (dT j) * d j).re - 2 * b * (starRingEnd ℂ T * dd).re)
      = q * ∑ j, (2 * b / a * (starRingEnd ℂ p * d j).im) * E j + normSq p * V0t
        - 2 * (starRingEnd ℂ T * (I * a * T + b * dd - V0 * p)).re := by
  simp only [Fin.sum_univ_three, hcomm, mul_re, mul_im, conj_re, conj_im, add_re, add_im, sub_re,
    sub_im, I_re, I_im, ofReal_re, ofReal_im, normSq_apply, div_re, div_im]
  field_simp
  ring

/-- **The balance of momentum of the charged wave at a point.** Further values: `Hm j k = 𝒟_j𝒟_kψ`
(so `dd = Σ Hm j j`), `G i = 𝒟_i𝒟²ψ`, `F j k = ∂_jA_k − ∂_kA_j` (so `(j × B)_i = Σ_m j_m F i m`),
`V0x i = ∂_iV₀`. Hypotheses (by hand from QM (44)): the two commutators, the second as
`𝒟_k𝒟_jψ = 𝒟_j𝒟_kψ + (iq/a) F_jk ψ`, and the antisymmetry of `F`. With the rates written
out by the product rule, the left side is `∂ₜg_i + ∂_jT_ij` for `g = a Im(conj ψ 𝒟ψ)` and
`T_ij = 2b Re(conj(𝒟_iψ) 𝒟_jψ) − δ_ij (b/2) ∇²|ψ|²`; the right side is
`(ρE + C × B)_i − n ∂_iV₀ + 2 Re(conj W 𝒟_iψ) − ∂_i Re(conj ψ W)`. -/
theorem wave_momentum_balance (a b q V0 : ℝ) (p T : ℂ) (d dT Td G : Fin 3 → ℂ)
    (Hm : Fin 3 → Fin 3 → ℂ) (E V0x : Fin 3 → ℝ) (F : Fin 3 → Fin 3 → ℝ) (ha : a ≠ 0)
    (hcomm : ∀ j, Td j = dT j + I * (q / a) * E j * p)
    (hF : ∀ j k, Hm k j = Hm j k + I * (q / a) * F j k * p) (hFa : ∀ j k, F k j = -F j k)
    (i : Fin 3) :
    a * (starRingEnd ℂ T * d i + starRingEnd ℂ p * Td i).im
        + (2 * b * ∑ j, (starRingEnd ℂ (Hm j i) * d j).re
            + 2 * b * (starRingEnd ℂ (d i) * ∑ j, Hm j j).re)
        - b / 2 * (2 * (starRingEnd ℂ (d i) * ∑ j, Hm j j + starRingEnd ℂ p * G i).re
            + 4 * ∑ j, (starRingEnd ℂ (Hm i j) * d j).re)
      = q * normSq p * E i + q * ∑ m, (2 * b / a * (starRingEnd ℂ p * d m).im) * F i m
        - normSq p * V0x i
        + 2 * (starRingEnd ℂ (I * a * T + b * ∑ j, Hm j j - V0 * p) * d i).re
        - (starRingEnd ℂ (d i) * (I * a * T + b * ∑ j, Hm j j - V0 * p)
            + starRingEnd ℂ p * (I * a * dT i + b * G i - V0 * d i - V0x i * p)).re := by
  have h10 : Hm 1 0 = Hm 0 1 + I * (q / a) * F 0 1 * p := hF 0 1
  have h20 : Hm 2 0 = Hm 0 2 + I * (q / a) * F 0 2 * p := hF 0 2
  have h21 : Hm 2 1 = Hm 1 2 + I * (q / a) * F 1 2 * p := hF 1 2
  have f10 : F 1 0 = -F 0 1 := hFa 0 1
  have f20 : F 2 0 = -F 0 2 := hFa 0 2
  have f21 : F 2 1 = -F 1 2 := hFa 1 2
  have f00 : F 0 0 = 0 := by have := hFa 0 0; linarith
  have f11 : F 1 1 = 0 := by have := hFa 1 1; linarith
  have f22 : F 2 2 = 0 := by have := hFa 2 2; linarith
  fin_cases i <;>
    simp only [Fin.sum_univ_three, hcomm, h10, h20, h21, f10, f20, f21, f00, f11, f22, mul_re,
      mul_im, conj_re, conj_im, add_re, add_im, sub_re, sub_im, I_re, I_im, ofReal_re, ofReal_im,
      normSq_apply, map_add, map_sub, map_mul, conj_I, conj_ofReal, neg_re, neg_im, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, div_re, div_im] <;>
    field_simp <;> ring

end

end AbstractPhysics.ClassicalPhysics.Electromagnetism
