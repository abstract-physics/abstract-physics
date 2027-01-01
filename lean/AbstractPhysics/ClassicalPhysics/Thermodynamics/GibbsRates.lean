import Mathlib

/-!
# Gibbs rates

Node of the theory: `ClassicalPhysics.Thermodynamics`.
-/

namespace AbstractPhysics.ClassicalPhysics.Thermodynamics

section

open Matrix Finset

open scoped ComplexOrder MatrixOrder

variable {ι : Type*}

/-- II.09.T01, joined with the derivative of the entropy. Along a change of the weights that keeps their
sum, at an instant where the weights are those of Gibbs for fixed energies, the rate of the entropy
`−Σ p log p` is `β` times the rate of heat `Σ E dp`. -/
theorem gibbs_entropy_rate (s : Finset ι) (p : ι → ℝ → ℝ) (dp E : ι → ℝ) (β lnZ t : ℝ)
    (hp : ∀ i ∈ s, HasDerivAt (p i) (dp i) t) (hpos : ∀ i ∈ s, p i t ≠ 0)
    (hG : ∀ i ∈ s, Real.log (p i t) = -β * E i - lnZ) (hsum : ∑ i ∈ s, dp i = 0) :
    HasDerivAt (fun x => ∑ i ∈ s, Real.negMulLog (p i x)) (β * ∑ i ∈ s, E i * dp i) t := by
  have h : HasDerivAt (fun x => ∑ i ∈ s, Real.negMulLog (p i x))
      (∑ i ∈ s, (-Real.log (p i t) - 1) * dp i) t := by
    apply HasDerivAt.fun_sum
    intro i hi
    exact (Real.hasDerivAt_negMulLog (hpos i hi)).comp t (hp i hi)
  convert h using 1
  have h1 : ∑ i ∈ s, (-Real.log (p i t) - 1) * dp i
      = ∑ i ∈ s, (β * (E i * dp i) + (lnZ - 1) * dp i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hG i hi]
    ring
  rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  ring

/-- II.09.T01, the split joined with the entropy. With levels that may move, at an instant of Gibbs
weights with `β ≠ 0`: the rate of the mean energy is the mean of the rates of the levels (the work term)
plus `β⁻¹` times the rate of the entropy. -/
theorem gibbs_energy_rate (s : Finset ι) (p E : ι → ℝ → ℝ) (dp dE : ι → ℝ) (β lnZ t : ℝ) (hβ : β ≠ 0)
    (hp : ∀ i ∈ s, HasDerivAt (p i) (dp i) t) (hE : ∀ i ∈ s, HasDerivAt (E i) (dE i) t)
    (hpos : ∀ i ∈ s, p i t ≠ 0)
    (hG : ∀ i ∈ s, Real.log (p i t) = -β * E i t - lnZ) (hsum : ∑ i ∈ s, dp i = 0) :
    HasDerivAt (fun x => ∑ i ∈ s, Real.negMulLog (p i x)) (β * ∑ i ∈ s, E i t * dp i) t ∧
    HasDerivAt (fun x => ∑ i ∈ s, p i x * E i x)
      (∑ i ∈ s, p i t * dE i + β⁻¹ * (β * ∑ i ∈ s, E i t * dp i)) t := by
  refine ⟨gibbs_entropy_rate s p dp (fun i => E i t) β lnZ t hp hpos hG hsum, ?_⟩
  have h : HasDerivAt (fun x => ∑ i ∈ s, p i x * E i x)
      (∑ i ∈ s, (dp i * E i t + p i t * dE i)) t :=
    HasDerivAt.fun_sum (fun i hi => (hp i hi).mul (hE i hi))
  convert h using 1
  rw [← mul_assoc, inv_mul_cancel₀ hβ, one_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The converse of the relation of rates. If one `β` gives `Σ log p · d = −β Σ E · d` for every change
`d` of the weights of sum nought (which is the relation of `gibbs_entropy_rate`), then `log p + β E` is
the same for all levels: the weights are Gibbs weights. -/
theorem gibbs_of_entropy_rate [DecidableEq ι] (s : Finset ι) (lnp E : ι → ℝ) (β : ℝ)
    (h : ∀ d : ι → ℝ, ∑ i ∈ s, d i = 0 → ∑ i ∈ s, lnp i * d i = -β * ∑ i ∈ s, E i * d i) :
    ∀ i ∈ s, ∀ j ∈ s, lnp i + β * E i = lnp j + β * E j := by
  intro i hi j hj
  by_cases hij : i = j
  · rw [hij]
  have key := h (fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0)) (by
    simp [Finset.sum_sub_distrib, hi, hj])
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', hi, hj, ite_true] at key
  linarith

end

end AbstractPhysics.ClassicalPhysics.Thermodynamics
