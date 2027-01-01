import Mathlib

/-! Further lemmas for chapter 17 (ATG.10.C01, ATG.10.T02, ATG.10.T05, ATG.10.C02):
the lattice of a pump or of a comb, the rule of the crystal orders in two coordinates, the lattice
of the differences of a multiple of a body, and the mismatch of a step with `b ^ 2 = t * b - d`. -/

namespace ArithmeticTensor.Chapter17Lemmas

/-- one lemma for ATG.10.C01 (2) and ATG.10.T06 (3) -/
theorem pump_or_comb_lattice (g k h s : ℤ) :
    (∃ a c : ℤ, h = a * g ∧ s = a * g + c * k) ↔ g ∣ h ∧ k ∣ s - h := by
  constructor
  · rintro ⟨a, c, rfl, rfl⟩; exact ⟨⟨a, by ring⟩, ⟨c, by ring⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩; exact ⟨a, c, by rw [ha]; ring, by linear_combination hc + ha⟩

/-- ATG.10.T02 (1) in the two coordinates (order, turn) -/
theorem two_coordinates (k h σ σ' : ℤ) :
    (∃ m : ℤ, (h * 1, h * σ) - (h, σ') = ((0 : ℤ), k * m)) ↔ k ∣ h * σ - σ' := by
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, by simpa using congrArg Prod.snd hm⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by ext <;> simp [hm]⟩

/-- ATG.10.T05 (1): the lattice of the differences is the same for the body and its multiple -/
theorem differences_of_multiple (S : Set ℤ) (n : ℕ) (D : AddSubgroup ℤ) :
    (∀ x y : Fin (n + 1) → ℤ, (∀ i, x i ∈ S) → (∀ i, y i ∈ S) → (∑ i, x i) - ∑ i, y i ∈ D) ↔
      ∀ a ∈ S, ∀ b ∈ S, a - b ∈ D := by
  constructor
  · intro H a ha b hb
    have := H (Fin.cons a fun _ => a) (Fin.cons b fun _ => a)
      (fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simpa using ha)
      (fun i => by refine Fin.cases ?_ (fun j => ?_) i <;> simp [ha, hb])
    simpa [Fin.sum_univ_succ] using this
  · intro H x y hx hy
    rw [← Finset.sum_sub_distrib]
    exact D.sum_mem fun i _ => H _ (hx i) _ (hy i)

/-- closure under the step gives closure under its inverse for b^2 = t b + 1 -/
theorem closed_under_inverse (M : AddSubgroup ℝ) (b : ℝ) (t : ℤ) (hb : b ≠ 0)
    (h : b ^ 2 = t * b + 1) (hM : ∀ x ∈ M, b * x ∈ M) : ∀ x ∈ M, b⁻¹ * x ∈ M := by
  intro x hx
  have e : b⁻¹ * x = b * x - t • x := by
    rw [zsmul_eq_mul]; field_simp; linear_combination (-x) * h
  rw [e]; exact M.sub_mem (hM x hx) (M.zsmul_mem hx t)

/-- MS read for the advance as well, with A: a cubic term is excluded -/
theorem no_cubic (b β : ℝ) (hb : 1 < b) (h : β * (b * 1) ^ 3 = b * (β * 1 ^ 3)) : β = 0 := by
  have : β * (b * (b ^ 2 - 1)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h | h
  · exact h
  · exfalso; have : 0 < b * (b ^ 2 - 1) := by apply mul_pos <;> nlinarith
    linarith

/-- general step b^2 = t b - d, cubic term -/
theorem cubic_general (b t d : ℝ) (h : b ^ 2 = t * b - d) :
    b ^ 6 - t * b ^ 3 + d = (t ^ 3 - 3 * t * d - t) * b ^ 3 - (d ^ 3 - d) := by
  have h3 : b ^ 3 = (t^2 - d) * b - t * d := by linear_combination (b + t) * h
  have : b ^ 6 = (b^3)^2 := by ring
  rw [this, h3]; linear_combination ((t^2-d)^2) * h

end ArithmeticTensor.Chapter17Lemmas
