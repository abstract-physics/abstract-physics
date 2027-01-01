import Mathlib
import PhaseOne.FoundationGeneral
import AbstractPhysics.AbstractStructure.Statistics.LevelMoments
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.TwoModeCorrelations
import AbstractPhysics.Unification.QuantumClassicalCorrespondence.MeanFieldAndOccupations
import AbstractPhysics.AbstractStructure.Statistics.WeightedMeans
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Readouts
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.AdditionEnergies
import AbstractPhysics.QuantumPhysics.QuantumFieldTheory.Evolution
import AbstractPhysics.AbstractStructure.Action.DirectionsAndSpin
import AbstractPhysics.Unification.QuantumClassicalCorrespondence.StateAndReadingVector
import AbstractPhysics.AbstractStructure.QuantumTheory.Measurement
import AbstractPhysics.AbstractStructure.QuantumTheory.CompositeStates

/-!
# Further parts of statements of Papers I and III

Short statements that close a clause of a statement of Paper I left by hand: I.03.T01 (2),
I.03.P01 with I.17.T02 and I.18.T03, I.20.T02 (2), I.06.T01, I.15.T01, I.09.T02 (1), I.12.C05,
I.19.T01 (3); and of Paper III: III.01.T06, III.03.T03, III.03.C01, III.05.T02, III.07.T02, III.10.T01, III.10.X01; of Paper II: II.02.T03, II.02.T04, II.03.P01, II.09.T01; of Paper IV: IV.02.T02. Tests on concrete instances: `PhaseOneTest.FurtherParts`.
-/

open Matrix
open AbstractPhysics.Unification.QuantumClassicalCorrespondence
open AbstractPhysics.AbstractStructure.Statistics
open AbstractPhysics.QuantumPhysics.QuantumFieldTheory
open AbstractPhysics.AbstractStructure.Action

namespace PhaseOne

/-- I.19.T01 (3): exact agreement on the whole domain, and no bijection at all between the two spaces. -/
theorem exact_agreement_no_bijection :
    PhaseOne.Agree (fun _ : Unit => (0 : ℝ)) (fun _ : Bool => (0 : ℝ)) (fun _ => true) Set.univ 0
      ∧ IsEmpty (Unit ≃ Bool) := by
  refine ⟨fun z _ => by simp, ⟨fun e => ?_⟩⟩
  have h := Fintype.card_congr e
  simp at h

/-- I.15.T01 (1), second clause. -/
theorem effect_weight_cyclic {n : Type*} [Fintype n] [DecidableEq n] (ρ B : Matrix n n ℂ) :
    (ρ * (Bᴴ * B)).trace = (B * ρ * Bᴴ).trace := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

/-- I.12.C05, both directions. -/
theorem dust_motion_iff {V : Type*} [AddCommGroup V] [Module ℝ V] (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (u a : V)
    (m μ : ℝ) (hu : g u u = -1) (ha : g u a = 0) : m • u + μ • a = 0 ↔ (m = 0 ∧ μ • a = 0) := by
  constructor
  · intro hc
    have h := congrArg (g u) hc
    simp [hu, ha] at h
    refine ⟨h, ?_⟩
    simpa [h] using hc
  · rintro ⟨hm, hμ⟩
    simp [hm, hμ]

/-- I.03.T01 (2). -/
theorem left_inverse_iff_injective {α β : Type*} [Nonempty α] (T : α → β) :
    (∃ S : β → α, ∀ x, S (T x) = x) ↔ Function.Injective T :=
  ⟨fun ⟨S, h⟩ => Function.LeftInverse.injective h, fun h => ⟨Function.invFun T, Function.leftInverse_invFun h⟩⟩

/-- I.06.T01 (2), forward: a composable propagator is a ratio of frames. -/
theorem propagator_is_ratio_of_frames {P α : Type*} (U : P → P → α → α) (hid : ∀ a x, U a a x = x)
    (hc : ∀ a b c x, U c b (U b a x) = U c a x) (o : P) :
    ∃ V : P → Equiv.Perm α, ∀ a b x, U b a x = V b ((V a).symm x) := by
  refine ⟨fun a => ⟨U a o, U o a, fun x => by rw [hc, hid], fun x => by rw [hc, hid]⟩, ?_⟩
  intro a b x
  simp [hc]

/-- I.06.T01 (2): the freedom of the frame, a right factor. -/
theorem frames_unique_up_to_right_factor {P α : Type*} (V W : P → Equiv.Perm α) (o : P)
    (h : ∀ a b x, V b ((V a).symm x) = W b ((W a).symm x)) :
    ∀ a x, V a x = W a ((W o).symm (V o x)) := by
  intro a x
  have := h o a (V o x)
  simpa using this

/-- I.09.T02 (1), first clause. -/
theorem aggregate_posSemidef {n m : ℕ} (V : Matrix (Fin n) (Fin m) ℝ) : (V * Vᵀ).PosSemidef := by
  simpa using Matrix.posSemidef_self_mul_conjTranspose V

/-- I.20.T02 (2), the image when the change of argument is onto. -/
theorem zero_set_image_of_surjective {Z Z' R R' : Type*} [Zero R] [Zero R'] (P : Z → R) (P' : Z' → R')
    (φ : Z → Z') (ψ : R → R') (h : ∀ z, P' (φ z) = ψ (P z)) (hψ : ∀ r, ψ r = 0 ↔ r = 0)
    (hφ : Function.Surjective φ) : {z' | P' z' = 0} = φ '' {z | P z = 0} := by
  ext z'
  constructor
  · intro hz
    obtain ⟨z, rfl⟩ := hφ z'
    exact ⟨z, by simpa [h, hψ] using hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    simp only [Set.mem_setOf_eq] at hz ⊢
    rw [h, hz]; exact (hψ 0).mpr rfl

/-- I.03.P01 / I.17.T02 / I.18.T03 for every finite family and all positive weights (law on the whole line). -/
theorem mean_commutes_all_families_iff_affine (F : ℝ → ℝ) :
    (∀ (ι : Type) (s : Finset ι) (w x : ι → ℝ), s.Nonempty → (∀ i ∈ s, 0 < w i) →
        F ((∑ i ∈ s, w i * x i) / ∑ i ∈ s, w i) = (∑ i ∈ s, w i * F (x i)) / ∑ i ∈ s, w i)
      ↔ ∀ x, F x = F 0 + x * (F 1 - F 0) := by
  constructor
  · intro h
    rw [← mean_commutes_iff_affine]
    intro x y t ht0 ht1
    rcases eq_or_lt_of_le ht0 with h0 | h0
    · subst h0; simp
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · subst h1; simp
    have := h Bool Finset.univ (fun b => if b then t else 1 - t) (fun b => if b then x else y)
      Finset.univ_nonempty (by intro i _; cases i <;> simp <;> linarith)
    simpa [add_comm] using this
  · intro h ι s w x hs hw
    have hpos : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs
    have e : ∀ i, F (x i) = (F 1 - F 0) * x i + F 0 := fun i => by rw [h (x i)]; ring
    simp_rw [e]
    rw [weighted_mean_affine s w x (F 1 - F 0) (F 0) hpos.ne', h]
    ring

/-- III.10.T01 (4): the value of the connected function. -/
theorem connected_value (ε₁ ε₂ g θ : ℝ) :
    ph (θ * (ε₁ + ε₂ + g)) - ph (θ * ε₁) * ph (θ * ε₂) = ph (θ * (ε₁ + ε₂)) * (ph (g * θ) - 1) := by
  have h : θ * (ε₁ + ε₂ + g) = θ * (ε₁ + ε₂) + g * θ := by ring
  have h' : θ * (ε₁ + ε₂) = θ * ε₁ + θ * ε₂ := by ring
  rw [h, ph_add, h', ph_add]; ring

/-- III.10.X01: the difference vanishes only at multiples of 2π. -/
theorem ph_eq_one_iff (x : ℝ) : ph x = 1 ↔ ∃ k : ℤ, x = 2 * Real.pi * k := by
  unfold ph
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have h2 : (x : ℂ) = ((2 * Real.pi * ((-n : ℤ) : ℝ) : ℝ) : ℂ) := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have : Complex.I * (x : ℂ) = Complex.I * (-(n : ℂ) * (2 * Real.pi)) := by
        have := hn; linear_combination -this
      have := mul_left_cancel₀ hI this
      rw [this]; push_cast; ring
    exact_mod_cast h2
  · rintro ⟨k, rfl⟩
    exact ⟨-k, by push_cast; ring⟩

/-- III.01.T06: the reading −1. -/
theorem direction_state_minus (u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) :
    dirMatrix u * ((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - dirMatrix u))
      = -((1 / 2 : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - dirMatrix u)) := by
  have hsq := dirMatrix_sq u
  rw [hu] at hsq
  simp only [Complex.ofReal_one, one_smul] at hsq
  rw [Matrix.mul_smul, mul_sub, mul_one, hsq, ← smul_neg, neg_sub]

/-- III.01.T06: a Hermitian idempotent of trace one has a unit vector. -/
theorem projection_vector_unit (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hH : ρᴴ = ρ) (ht : ρ.trace = 1)
    (hP : ρ * ρ = ρ) :
    (vectorOfState ρ) 0 ^ 2 + (vectorOfState ρ) 1 ^ 2 + (vectorOfState ρ) 2 ^ 2 = 1 := by
  have h := state_purity (vectorOfState ρ)
  rw [state_of_vector_of_state ρ hH ht, hP, ht] at h
  have h' : (1 : ℝ) = (1 + ((vectorOfState ρ) 0 ^ 2 + (vectorOfState ρ) 1 ^ 2 + (vectorOfState ρ) 2 ^ 2)) / 2 := by
    exact_mod_cast h
  linarith

/-- III.05.T02: a symmetric function that does not vanish on repeated labels. -/
theorem symmetric_function_on_repeated {ι : Type*} [Nonempty ι] (n : ℕ) :
    ∃ f : (Fin n → ι) → ℂ, (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → ι), f (x ∘ σ) = f x) ∧
      ∃ x : Fin n → ι, (∀ i j, x i = x j) ∧ f x ≠ 0 :=
  ⟨fun _ => 1, fun _ _ => rfl, fun _ => Classical.arbitrary ι, fun _ _ => rfl, one_ne_zero⟩


section Kinematics

open Real

/-- II.02.T04 (2): phase kept in the hyperbolic member form. -/
theorem hyperbolic_phase_kept (η c ω k dt dx : ℝ) (hc : c ≠ 0) :
    (cosh η * ω + c * sinh η * k) * (cosh η * dt + sinh η * dx / c)
      - (cosh η * k + sinh η * ω / c) * (c * sinh η * dt + cosh η * dx) = ω * dt - k * dx := by
  have h := Real.cosh_sq η
  field_simp
  linear_combination (c * (ω * dt - k * dx)) * h

/-- II.02.T03 (3): the rates ±c are fixed by composition with every member. -/
theorem fixed_rates_of_member (c η : ℝ) (hc : 0 < c) :
    (c * tanh η + c) / (1 + (c * tanh η) * c / c ^ 2) = c ∧
    (c * tanh η + -c) / (1 + (c * tanh η) * (-c) / c ^ 2) = -c := by
  have h1 : -1 < tanh η := Real.neg_one_lt_tanh η
  have h2 : tanh η < 1 := Real.tanh_lt_one η
  have hc' : c ≠ 0 := hc.ne'
  constructor
  · have e : 1 + c * tanh η * c / c ^ 2 = 1 + tanh η := by field_simp
    have h0 : 1 + tanh η ≠ 0 := by linarith
    rw [e, div_eq_iff h0]; ring
  · have e : 1 + c * tanh η * (-c) / c ^ 2 = 1 - tanh η := by field_simp; ring
    have h0 : 1 - tanh η ≠ 0 := by linarith
    rw [e, div_eq_iff h0]; ring

/-- II.09.T01 (2): along weights of constant sum the rates add to zero. -/
theorem rates_sum_zero {ι : Type*} (s : Finset ι) (p : ι → ℝ → ℝ) (dp : ι → ℝ) (t : ℝ)
    (hp : ∀ i ∈ s, HasDerivAt (p i) (dp i) t) (h1 : ∀ x, ∑ i ∈ s, p i x = 1) :
    ∑ i ∈ s, dp i = 0 := by
  have h := HasDerivAt.fun_sum hp
  have h' : HasDerivAt (fun x => ∑ i ∈ s, p i x) 0 t := by
    simp only [h1]; exact hasDerivAt_const t 1
  exact h.unique h'

/-- II.03.P01 on a class of bodies. -/
theorem free_fall_class {ι : Type*} (mi mg a : ι → ℝ) (g : ℝ) (hg : g ≠ 0) (hmi : ∀ b, mi b ≠ 0)
    (hmot : ∀ b, mi b * a b = mg b * g) :
    ((∃ b, mi b ≠ mg b) → (fun b (x : ℝ) => mi b * x) ≠ fun b x => mg b * x) ∧
    ((∀ b, ∀ x : ℝ, mi b * x = mg b * x) ↔ ∀ b, mi b = mg b) ∧
    ((∀ b, mi b = mg b) ↔ ∀ b, a b = g) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨b, hb⟩ h
    have := congrFun (congrFun h b) 1
    simp at this; exact hb this
  · constructor
    · intro h b; simpa using h b 1
    · intro h b x; rw [h b]
  · constructor
    · intro h b
      have := hmot b; rw [h b] at this
      have hm : mg b ≠ 0 := h b ▸ hmi b
      exact mul_left_cancel₀ hm this
    · intro h b
      have := hmot b; rw [h b] at this
      exact mul_right_cancel₀ hg this

end Kinematics

/-- I.17.X01, III.10.X01: the difference vanishes exactly at multiples of 2π. -/
theorem mixtures_difference_zero_iff (ε₁ g θ : ℝ) :
    ph (θ * ε₁) * (ph (g * θ) - 1) / 2 = 0 ↔ ∃ k : ℤ, g * θ = 2 * Real.pi * k := by
  rw [div_eq_zero_iff, mul_eq_zero, sub_eq_zero, PhaseOne.ph_eq_one_iff]
  constructor
  · rintro ((h | h) | h)
    · exact absurd h (ph_ne_zero _)
    · exact h
    · norm_num at h
  · intro h; exact Or.inl (Or.inr h)

/-- III.07.T02 (3): the energy from the increments of N2 with one coupling. -/
theorem energy_formula (E : ℕ → ℕ → ℝ) (ε₁ ε₂ g : ℝ)
    (h1 : ∀ n m, E (n + 1) m - E n m = ε₁ + g * m) (h2 : ∀ n m, E n (m + 1) - E n m = ε₂ + g * n)
    (h0 : E 0 0 = 0) (n m : ℕ) : E n m = ε₁ * n + ε₂ * m + g * n * m := by
  refine energy_unique_from_increments E (fun n m => ε₁ * n + ε₂ * m + g * n * m)
    (fun n m => ε₁ + g * m) (fun n m => ε₂ + g * n) h1 h2 ?_ ?_ ?_ n m
  · intro n m; push_cast; ring
  · intro n m; push_cast; ring
  · simp [h0]

/-- IV.02.T02, I.16.T01 (2): every reduced family of a family that composes composes. -/
theorem reduced_family_composes {α β T : Type*} [Add T] (P : α → β) (hP : Function.Surjective P)
    (Uh : T → α → α) (hcomp : ∀ t s g, Uh (t + s) g = Uh t (Uh s g))
    (V : T → β → β) (hV : ∀ t g, P (Uh t g) = V t (P g)) : ∀ t s b, V (t + s) b = V t (V s b) := by
  intro t s b
  obtain ⟨g, rfl⟩ := hP b
  rw [← hV, hcomp, hV, hV]

/-- I.03.T01 (2) for partial actions: a left inverse on the range exactly when injective on the domain. -/
theorem partial_left_inverse_iff_injective {α β : Type*} (T : α → Option β) :
    (∃ S : β → Option α, ∀ x y, T x = some y → S y = some x)
      ↔ ∀ x x' y, T x = some y → T x' = some y → x = x' := by
  classical
  constructor
  · rintro ⟨S, hS⟩ x x' y h h'
    have a := hS x y h
    have b := hS x' y h'
    rw [a] at b
    exact Option.some.inj b
  · intro h
    refine ⟨fun y => if hy : ∃ x, T x = some y then some hy.choose else none, ?_⟩
    intro x y hxy
    have hy : ∃ x, T x = some y := ⟨x, hxy⟩
    simp only [hy, ↓reduceDIte]
    exact congrArg some (h _ _ y hy.choose_spec hxy)

section Updates

open AbstractPhysics.AbstractStructure.QuantumTheory Matrix
open scoped ComplexOrder

variable {n κ : Type*} [Fintype n] [DecidableEq n] [Fintype κ]

/-- III.03.T03 (2), (3) for the normalized update. -/
theorem normalized_update_repeats_excludes (P Q ρ : Matrix n n ℂ) (c : ℂ) (hP2 : P * P = P)
    (hQP : Q * P = 0) :
    P * (c • (P * ρ * P)) * P = c • (P * ρ * P) ∧ Q * (c • (P * ρ * P)) * Q = 0 := by
  constructor
  · rw [Matrix.mul_smul, Matrix.smul_mul, projection_update_repeats P ρ hP2]
  · rw [Matrix.mul_smul, Matrix.smul_mul, projection_update_excludes P Q ρ hQP, smul_zero]

/-- III.03.C01 with the two conditions asked of states only. -/
theorem update_unique_of_states (K : κ → Matrix n n ℂ) (P : Matrix n n ℂ) (hP : Pᴴ = P) (hP2 : P * P = P)
    (hw : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 →
      (∑ a, K a * ρ * (K a)ᴴ).trace = (P * ρ).trace)
    (hc : ∀ ρ : Matrix n n ℂ, ρ.PosSemidef → ρ.trace = 1 → P * ρ * P = ρ →
      ∑ a, K a * ρ * (K a)ᴴ = ρ)
    (ρ : Matrix n n ℂ) (hρ : ρ.PosSemidef) : ∑ a, K a * ρ * (K a)ᴴ = P * ρ * P := by
  have scale : ∀ (σ : Matrix n n ℂ), σ.PosSemidef → σ.trace ≠ 0 →
      (σ.trace⁻¹ • σ).PosSemidef ∧ (σ.trace⁻¹ • σ).trace = 1 := by
    intro σ hσ h0
    refine ⟨?_, by rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ h0]⟩
    have hnn : 0 ≤ σ.trace := hσ.trace_nonneg
    exact hσ.smul (inv_nonneg.mpr hnn)
  have lin : ∀ (c : ℂ) (σ : Matrix n n ℂ),
      ∑ a, K a * (c • σ) * (K a)ᴴ = c • ∑ a, K a * σ * (K a)ᴴ := by
    intro c σ; rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
  refine update_unique K P hP hP2 ?_ ?_ ρ hρ
  · intro σ hσ
    by_cases h0 : σ.trace = 0
    · have : σ = 0 := hσ.trace_eq_zero_iff.mp h0
      subst this; simp
    · obtain ⟨h1, h2⟩ := scale σ hσ h0
      have := hw _ h1 h2
      rw [lin, Matrix.trace_smul, Matrix.mul_smul, Matrix.trace_smul] at this
      exact smul_right_injective _ (inv_ne_zero h0) this
  · intro σ hσ hfix
    by_cases h0 : σ.trace = 0
    · have : σ = 0 := hσ.trace_eq_zero_iff.mp h0
      subst this; simp
    · obtain ⟨h1, h2⟩ := scale σ hσ h0
      have := hc _ h1 h2 (by rw [Matrix.mul_smul, Matrix.smul_mul, hfix])
      rw [lin] at this
      exact smul_right_injective _ (inv_ne_zero h0) this

end Updates

section FurtherOwn

/-- The square of the norm along a unit direction is the square of the parameter: a relation
of frequency and wave number that depends on `‖k‖` only is, along every direction, the same
function of one real variable (I.08.C01, I.08.X02, IV.01.C01, IV.01.T01, IV.01.X01). -/
theorem norm_sq_along_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E)
    (he : ‖e‖ = 1) (κ : ℝ) : ‖κ • e‖ ^ 2 = κ ^ 2 := by
  rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]

/-- The square-root branch along a unit direction. -/
theorem sqrt_branch_along_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E)
    (he : ‖e‖ = 1) (c Ω κ : ℝ) :
    Real.sqrt (c ^ 2 * ‖κ • e‖ ^ 2 + Ω ^ 2) = Real.sqrt (c ^ 2 * κ ^ 2 + Ω ^ 2) := by
  rw [norm_sq_along_unit e he]

/-- The branch `a ω = b ‖k‖² + V` along a unit direction, with its value at rest `V / a`. -/
theorem quadratic_branch_along_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (e : E)
    (he : ‖e‖ = 1) (a b V κ : ℝ) :
    (b * ‖κ • e‖ ^ 2 + V) / a = (b * κ ^ 2 + V) / a ∧ (b * ‖(0 : ℝ) • e‖ ^ 2 + V) / a = V / a := by
  rw [norm_sq_along_unit e he, norm_sq_along_unit e he]
  exact ⟨rfl, by simp⟩

/-- The two-point function of the second mode in the state without quanta (III.10.T01,
I.17.C01): `C₂ = e^{-i θ ε₂}`. -/
theorem two_point_value₂ (ε₁ ε₂ g θ : ℝ) :
    heis ε₁ ε₂ g θ lower₂ (raise₂ (basis 0 0)) 0 0 = ph (θ * ε₂) := by
  rw [lower₂_evolved]
  simp [lower₂, raise₂, basis]

/-- The evolution undoes its inverse. -/
theorem evolve_unevolve (ε₁ ε₂ g θ : ℝ) (h : Occ) :
    evolve ε₁ ε₂ g θ (unevolve ε₁ ε₂ g θ h) = h := by
  funext n m
  simp only [evolve, unevolve]
  rw [← mul_assoc, mul_comm (ph (θ * en ε₁ ε₂ g n m)), ph_neg_mul, sub_self]
  simp [ph]

/-- A product evolved as a whole is the product of the evolved operators (III.10.T01). -/
theorem heis_comp (ε₁ ε₂ g θ : ℝ) (A B : Occ → Occ) (f : Occ) :
    heis ε₁ ε₂ g θ (A ∘ B) f = heis ε₁ ε₂ g θ A (heis ε₁ ε₂ g θ B f) := by
  simp only [heis, Function.comp, evolve_unevolve]

/-- The two weights of a reading along one fixed axis do not determine the direction
(III.01.T06): two different unit vectors with the same component along the third axis. -/
theorem axis_weights_do_not_fix_direction :
    ∃ u v : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ≠ v ∧ u ⬝ᵥ ![0, 0, 1] = v ⬝ᵥ ![0, 0, 1] := by
  refine ⟨![1, 0, 0], ![0, 1, 0], ?_, ?_, ?_, ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]
  · intro h
    have := congrFun h 0
    simp at this
  · simp [dotProduct, Fin.sum_univ_three]

/-- The second derivative of `ln Z` is the variance of the energy (II.08.T01, I.13.T06). -/
theorem log_partition_second_derivative {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (E : ι → ℝ) (β : ℝ) :
    HasDerivAt (deriv fun b => Real.log (levelMoment s E 0 b))
      (levelMoment s E 2 β / levelMoment s E 0 β
        - (levelMoment s E 1 β / levelMoment s E 0 β) ^ 2) β := by
  have h1 : (deriv fun b => Real.log (levelMoment s E 0 b))
      = fun b => -(levelMoment s E 1 b / levelMoment s E 0 b) := by
    funext b
    exact (finite_levels_assembled s hs E b).2.1.deriv
  rw [h1]
  have h := (finite_levels_assembled s hs E β).2.2.1.neg
  convert h using 1
  simp

end FurtherOwn

end PhaseOne
