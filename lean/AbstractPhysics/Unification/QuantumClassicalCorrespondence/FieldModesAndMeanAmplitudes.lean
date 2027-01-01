import Mathlib
import AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations

/-!
# Field modes and mean amplitudes

Node of the theory: `Unification.QuantumClassicalCorrespondence`.
-/

namespace AbstractPhysics.Unification.QuantumClassicalCorrespondence

section

open Matrix Finset

open scoped ComplexOrder

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- and the energy equals the energy of the mean field (plus half quanta) exactly for joint eigenvectors. -/
theorem remainder_zero_iff {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a₀ : ℝ) (ω : ι → ℝ) (ha : 0 < a₀) (hω : ∀ j, 0 < ω j) (ψ : E) (v : ι → E) (hψ : ‖ψ‖ = 1) :
    ∑ j, a₀ * ω j * ‖v j - inner ℂ ψ (v j) • ψ‖ ^ 2 = 0 ↔ ∀ j, ∃ z : ℂ, v j = z • ψ := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => by have := hω j; positivity]
  refine ⟨fun h j => ⟨inner ℂ ψ (v j), ?_⟩, fun h j _ => ?_⟩
  · have h0 := h j (Finset.mem_univ j)
    have := (mul_ne_zero ha.ne' (hω j).ne')
    simpa [this, sub_eq_zero, ha.ne', (hω j).ne'] using h0
  · obtain ⟨z, hz⟩ := h j
    simp [hz, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]

end

end AbstractPhysics.Unification.QuantumClassicalCorrespondence

namespace AbstractPhysics.Unification.QuantumClassicalCorrespondence

section

open Complex

theorem mode_energy (ρ ω a₀ q v : ℝ) (hρ : 0 < ρ) (hω : 0 < ω) (ha : 0 < a₀) :
    ρ / 2 * v ^ 2 + ρ / 2 * ω ^ 2 * q ^ 2
      = a₀ * ω * Complex.normSq (((ρ * ω * q : ℝ) + (ρ * v : ℝ) * I) / (Real.sqrt (2 * ρ * ω * a₀) : ℂ)) := by
  have hpos : 0 < 2 * ρ * ω * a₀ := by positivity
  rw [map_div₀, Complex.normSq_add_mul_I, Complex.normSq_ofReal, Real.mul_self_sqrt hpos.le]
  field_simp
  ring

theorem mode_equation (ρ ω a₀ : ℝ) (q v : ℝ → ℝ) (F : ℝ → ℝ) (t : ℝ) (hρ : 0 < ρ)
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v (-(ω ^ 2 * q t) + F t / ρ) t) :
    HasDerivAt (fun s => (((ρ * ω * q s : ℝ) : ℂ) + ((ρ * v s : ℝ) : ℂ) * I) / (Real.sqrt (2 * ρ * ω * a₀) : ℂ))
      (-(I * ω) * ((((ρ * ω * q t : ℝ) : ℂ) + ((ρ * v t : ℝ) : ℂ) * I) / (Real.sqrt (2 * ρ * ω * a₀) : ℂ))
        + I * (F t : ℂ) / (Real.sqrt (2 * ρ * ω * a₀) : ℂ)) t := by
  have h1 : HasDerivAt (fun s => ((ρ * ω * q s : ℝ) : ℂ)) ((ρ * ω * v t : ℝ) : ℂ) t := by
    have := (hq.const_mul (ρ * ω)).ofReal_comp
    simpa [mul_assoc] using this
  have h2 : HasDerivAt (fun s => ((ρ * v s : ℝ) : ℂ)) ((ρ * (-(ω ^ 2 * q t) + F t / ρ) : ℝ) : ℂ) t := by
    have := (hv.const_mul ρ).ofReal_comp
    simpa using this
  have h3 := (h1.add (h2.mul_const I)).div_const (Real.sqrt (2 * ρ * ω * a₀) : ℂ)
  convert h3 using 1
  have hρ' : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]; ring

theorem energy_of_modes {ι : Type*} [Fintype ι] (ρ a₀ : ℝ) (ω q v : ι → ℝ) (hρ : 0 < ρ) (hω : ∀ j, 0 < ω j) (ha : 0 < a₀) :
    ∑ j, (ρ / 2 * v j ^ 2 + ρ / 2 * ω j ^ 2 * q j ^ 2)
      = ∑ j, a₀ * ω j * Complex.normSq (((ρ * ω j * q j : ℝ) + (ρ * v j : ℝ) * I) / (Real.sqrt (2 * ρ * ω j * a₀) : ℂ)) :=
  Finset.sum_congr rfl fun j _ => mode_energy ρ (ω j) a₀ (q j) (v j) hρ (hω j) ha

theorem energy_split_of_modes {ι : Type*} [Fintype ι] (a₀ : ℝ) (ω num rem : ι → ℝ) (α : ι → ℂ)
    (h : ∀ j, num j = Complex.normSq (α j) + rem j) :
    ∑ j, a₀ * ω j * (num j + 1 / 2)
      = ∑ j, a₀ * ω j * Complex.normSq (α j) + ∑ j, a₀ * ω j * rem j + ∑ j, a₀ * ω j / 2 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h j]; ring

end

end AbstractPhysics.Unification.QuantumClassicalCorrespondence

namespace AbstractPhysics.Unification.QuantumClassicalCorrespondence

section

open Matrix Finset

open scoped ComplexOrder

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- Statement 4 of P14 with its remainder: finitely many modes, `v j` the lowered vector of mode `j`. -/
theorem energy_split_of_state {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (a₀ : ℝ) (ω : ι → ℝ) (ψ : E) (v : ι → E) (hψ : ‖ψ‖ = 1) :
    ∑ j, a₀ * ω j * (‖v j‖ ^ 2 + 1 / 2)
      = ∑ j, a₀ * ω j * Complex.normSq (inner ℂ ψ (v j))
        + ∑ j, a₀ * ω j * ‖v j - inner ℂ ψ (v j) • ψ‖ ^ 2 + ∑ j, a₀ * ω j / 2 :=
  AbstractPhysics.Unification.QuantumClassicalCorrespondence.energy_split_of_modes a₀ ω (fun j => ‖v j‖ ^ 2) (fun j => ‖v j - inner ℂ ψ (v j) • ψ‖ ^ 2)
    (fun j => inner ℂ ψ (v j)) fun j => by
      rw [AbstractPhysics.Unification.QuantumClassicalCorrespondence.mean_amplitude_pythagoras ψ (v j) hψ, Complex.normSq_eq_norm_sq]

end

end AbstractPhysics.Unification.QuantumClassicalCorrespondence
