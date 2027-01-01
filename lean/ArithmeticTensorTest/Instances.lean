import ArithmeticTensor

/-!
# Instances of the statements of `ArithmeticTensor`

Each example applies a theorem to explicit data. They show that the hypotheses can be met; they are
not a second proof.
-/

namespace ArithmeticTensorTest

open ArithmeticTensor Real

/-- The powers of two as the common solution of shift and doubling. -/
example : (fun n : ℕ => (2 : ℕ) ^ n) 5 = 32 := by norm_num

example (G : ℕ → ℕ) (h0 : G 0 = 1) (h : shift G = leftMul 2 G) : G 5 = 32 := by
  rw [powers_of_agreement 2 G h0 h 5]
  norm_num

example (G : ℕ → ℕ) (h : shift G = leftMul 3 G) : G 7 = 9 * G 5 := by
  have := two_step 3 G h 5
  simpa using this

/-- The evaluation by the trace of the logarithm vanishes on an idempotent. -/
example (P : ℝ → ℝ) (hP : ∀ x y, P (x * y) = P x + P y) : P 1 = 0 :=
  additive_evaluation_vanishes P hP 1 (by norm_num)

/-- A quantity that rises by one in each step has no closed orbit. -/
example (N : ℕ) (hN : 0 < N) (x : ℤ) : (fun y : ℤ => y + 1)^[N] x ≠ x :=
  no_cycle_of_strict_increase (fun y : ℤ => y + 1) (fun y => (y : ℝ))
    (fun y => by push_cast; linarith) N hN x

/-- The soft maximum of two equal terms at width one is the term plus `log 2`. -/
example : soft 1 (fun _ : Fin 2 => (0 : ℝ)) = Real.log 2 := by
  simp [soft]

example (a : Fin 3 → ℝ) (i : Fin 3) : a i ≤ soft 2 a := soft_ge_max 2 (by norm_num) a i

/-- The entropy of three classes is at most `log 3`. -/
example (t : Fin 3 → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : ∑ i, t i = 1) :
    ∑ i, Real.negMulLog (t i) ≤ Real.log 3 := by
  simpa using entropy_le_log_card t ht hs

/-- The balance of the integer twelve: two times `log 2` plus `log 3`. -/
example : (Nat.factorization 12).sum (fun p t => (1 : ℝ) * (t * Real.log p)) = 1 * Real.log (12 : ℕ) :=
  scalar_balance 12 1

/-- The loss at two of `diag (1, 2)` at scale one is `log (4/3)`. -/
example : lossTwo 1 = Real.log (4 / 3) := by
  unfold lossTwo
  rw [Real.rpow_neg (by norm_num), Real.rpow_one]
  norm_num

example : lossTwo 1 < lossTwo 2 := loss_two_strictMono (by norm_num)

/-- A function of the scale that repeats under doubling and does not decrease is constant. -/
example (L : ℝ → ℝ) (hmono : ∀ a b, 0 < a → a ≤ b → L a ≤ L b) (hper : ∀ l, 0 < l → L (2 * l) = L l) :
    L 1 = L 3 :=
  scale_period_constant L 2 (by norm_num) hmono hper 1 3 (by norm_num) (by norm_num)

/-- The identity map admits an invariant mean. -/
example {X : Type} [TopologicalSpace X] [DiscreteTopology X] [Nonempty X] :
    ∃ M : (BoundedContinuousFunction X ℝ) →ₗ[ℝ] ℝ, M 1 = 1 :=
  let ⟨M, h1, _, _⟩ := invariant_mean_one_generator (X := X) id
  ⟨M, h1⟩

/-- The level function at coincident end distances: `u = D`, `v = 0`. -/
example : levelFn 1 1 0 ≤ 0 := level_at_D_nonpos 1 0 (by norm_num) (by norm_num) (by norm_num)

example (A B : Equiv.Perm (Fin 3)) (h : A * B = B * A) : B⁻¹ * A⁻¹ * B * A = 1 :=
  (commutator_trivial_iff A B).mpr h

/-- A reading that starts at one and doubles is the sequence of the powers of two, and conversely. -/
example (r : ℕ → ℕ) : (r 0 = 1 ∧ ∀ n, r (n + 1) = 2 * r n) ↔ ∀ n, r n = 2 ^ n := stepwise_test_iff 2 r

/-- The level function with end points at distance one has exactly one root for `v = 0`. -/
example : ∃! u : ℝ, 1 ≤ u ∧ levelFn 1 u 0 = 0 :=
  level_root_existsUnique 1 0 (by norm_num) (by norm_num) (by norm_num)

/-- The second power of a tensor at one site with two indices, in regrouped indices. -/
example (T : (Unit → Fin 2) → ℚ) (w : Unit → Fin 2 → Fin 2) :
    tensorPow T 2 ((regroup 2).symm w) = T (fun x => w x 0) * T (fun x => w x 1) := by
  rw [regroup_power]
  simp [Fin.prod_univ_two]

/-- No period shorter than a half turn for the occupation. -/
example : ¬ ∀ θ : ℝ, Real.cos (θ + 1) ^ 2 = Real.cos θ ^ 2 :=
  occupation_least_period 1 (by norm_num) (by linarith [Real.pi_gt_three])

example : (1 / (2 : ℚ) ^ (3 + 1)) ∉ AddSubgroup.closure ({1 / 2, 1 / 4, 1 / 8} : Set ℚ) := by
  apply dyadic_not_finitely_generated 3
  intro s hs
  rcases hs with rfl | rfl | rfl
  · exact ⟨4, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨1, by norm_num⟩

/-- Labels two and three together tell all phases apart. -/
example : ∀ z : ℂˣ, (∀ i ∈ (Finset.univ : Finset (Fin 2)), z ^ (![2, 3] : Fin 2 → ℤ) i = 1) → z = 1 := by
  apply (Electromagnetism.jointly_faithful_iff _ _).mpr
  intro p hp
  by_cases h : (p : ℤ) ∣ 2
  · refine ⟨1, by simp, fun h3 => ?_⟩
    have h1 : (p : ℤ) ∣ 1 := by simpa using dvd_sub (show (p : ℤ) ∣ 3 from h3) h
    exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1)
  · exact ⟨0, by simp, h⟩

/-- The hypotheses on the evolution of the free field are satisfied by the quarter turn itself. -/
example : ∀ e b : Fin 2 → ℂ, Electromagnetism.formRate 1 1 0 (Complex.I • Electromagnetism.J)
    (-Complex.I • Electromagnetism.J) 0 e b = 0 := by
  intro e b
  simp [Electromagnetism.formRate, Electromagnetism.J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Three stages from the label two to the label twenty-four. -/
example : (2 : ℕ).primeFactorsList.length + 3 ≤ (24 : ℕ).primeFactorsList.length :=
  CoherentLabels.number_of_stages (fun i => 2 * 2 ^ (min i 2) * (if i = 3 then 3 else 1)) 3
    (by intro i hi; interval_cases i <;> norm_num) (by intro i hi; interval_cases i <;> norm_num)

end ArithmeticTensorTest
