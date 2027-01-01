import PhaseOne.DenseScales

namespace PhaseOneTest

open PhaseOne MeasureTheory Filter Topology

/-- The loss `min (2 λ) 3` at the scales 1 and 2: values 2 and 3. -/
theorem test_pointwise_scale_change : (0 : ℝ) ≤ 3 - 2 ∧ (3 : ℝ) - 2 ≤ (2 - 1) / 1 * 2 :=
  pointwise_scale_change 2 3 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem test_mean_scale_change {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (La Lb : Ω → ℝ)
    (hmono : ∀ ω, La ω ≤ Lb ω) (hratio : ∀ ω, Lb ω / 3 ≤ La ω / 2) (hIa : Integrable La μ)
    (hIb : Integrable Lb μ) (hmean : ∫ ω, La ω ∂μ ≤ 2 * 5) : ∫ ω, |Lb ω - La ω| ∂μ ≤ (3 - 2) * 5 :=
  mean_scale_change μ La Lb 2 3 5 (by norm_num) (by norm_num) hmono hratio hIa hIb hmean

/-- The linear family `λ ↦ 5 λ` (the case of one integer) is Lipschitz with the constant 5. -/
theorem test_lipschitz_of_mean_bound : LipschitzOnWith 5 (fun x : ℝ => 5 * x) (Set.Ioi 0) :=
  lipschitz_of_mean_bound (fun x : ℝ => 5 * x) 5 (fun a b _ hab => by
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
      abs_of_pos (sub_pos.mpr hab)]
    simp [mul_comm])

theorem test_agree_on_dense_scales (F G : ℝ → ℝ) (S : Set ℝ) (hF : LipschitzOnWith 5 F (Set.Ioi 0))
    (hG : LipschitzOnWith 5 G (Set.Ioi 0)) (hS : S ⊆ Set.Ioi 0) (hdense : Set.Ioi (0 : ℝ) ⊆ closure S)
    (hFG : Set.EqOn F G S) : F 7 = G 7 :=
  agree_on_dense_scales F G 5 S hF hG hS hdense hFG (by norm_num : (7 : ℝ) ∈ Set.Ioi 0)

theorem test_limit_is_value (F : ℝ → ℝ) (hF : LipschitzOnWith 5 F (Set.Ioi 0)) (u : ℕ → ℝ)
    (hu : ∀ n, 0 < u n) (hlim : Tendsto u atTop (𝓝 2)) : Tendsto (fun n => F (u n)) atTop (𝓝 (F 2)) :=
  limit_is_value F 5 hF u 2 hu (by norm_num) hlim

theorem test_limit_exists_from_dense (F : ℝ → ℝ) (S : Set ℝ) (hF : LipschitzOnWith 5 F S) (u : ℕ → ℝ)
    (hu : ∀ n, u n ∈ S) (hlim : Tendsto u atTop (𝓝 2)) : ∃ y, Tendsto (fun n => F (u n)) atTop (𝓝 y) :=
  limit_exists_from_dense F 5 S hF u hu 2 hlim

theorem test_extension_keeps_bound (F : ℝ → ℝ) (S : Set ℝ) (hF : LipschitzOnWith 5 F S)
    (hc : ContinuousOn F (closure S)) : LipschitzOnWith 5 F (closure S) :=
  extension_keeps_bound F 5 S hF hc

/-- A concrete instance: the linear family on the positive rational scales. -/
theorem test_extension_exists :
    ∃ G : ℝ → ℝ, LipschitzOnWith 5 G (closure (Set.Ioi (0 : ℝ) ∩ Set.range ((↑) : ℚ → ℝ)))
      ∧ Set.EqOn G (fun x : ℝ => 5 * x) (Set.Ioi (0 : ℝ) ∩ Set.range ((↑) : ℚ → ℝ)) :=
  extension_exists (fun x : ℝ => 5 * x) 5 _ (test_lipschitz_of_mean_bound.mono Set.inter_subset_left)

theorem test_dilation_lipschitz : LipschitzOnWith (2 * 5) (fun x : ℝ => (5 : ℝ) * (((2 : NNReal) : ℝ) * x)) (Set.Ioi 0) :=
  dilation_lipschitz (fun x : ℝ => 5 * x) 5 2 (by norm_num) test_lipschitz_of_mean_bound

end PhaseOneTest
#print axioms PhaseOne.pointwise_scale_change
#print axioms PhaseOne.mean_scale_change
#print axioms PhaseOne.lipschitz_of_mean_bound
#print axioms PhaseOne.agree_on_dense_scales
#print axioms PhaseOne.limit_is_value
#print axioms PhaseOne.limit_exists_from_dense
#print axioms PhaseOne.extension_keeps_bound
#print axioms PhaseOne.extension_exists
#print axioms PhaseOne.dilation_lipschitz
