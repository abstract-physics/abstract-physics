import Mathlib

/-!
# Field and matter balance

Node of the theory: `ClassicalPhysics.Electromagnetism`.
-/

namespace AbstractPhysics.ClassicalPhysics.Electromagnetism

section

open Finset Matrix

abbrev E3 := Fin 3 → ℝ

def e (j : Fin 3) : E3 := Pi.single j 1

/-- the stress of statement 3 as a function of the values -/
noncomputable def stressT (ρ H : ℝ) (X Y : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  ρ * (X i * X j - (if i = j then (X 0 * X 0 + X 1 * X 1 + X 2 * X 2) / 2 else 0))
    + H * (Y i * Y j - (if i = j then (Y 0 * Y 0 + Y 1 * Y 1 + Y 2 * Y 2) / 2 else 0))

/-- `-(∂ₜ(ρX))×Y - ρ X×Yₜ` is the rate of `g = -ρ X×Y`. -/
theorem momentum_density_rate (ρ : ℝ → ℝ) (X Y : ℝ → Fin 3 → ℝ) (t : ℝ) (ρXt Yt : Fin 3 → ℝ)
    (h1 : ∀ i, HasDerivAt (fun s => ρ s * X s i) (ρXt i) t) (h2 : ∀ i, HasDerivAt (fun s => Y s i) (Yt i) t) (i : Fin 3) :
    HasDerivAt (fun s => -(ρ s * (X s ⨯₃ Y s) i)) (-((ρXt ⨯₃ Y t) i) - ρ t * (X t ⨯₃ Yt) i) t := by
  fin_cases i <;> simp only [cross_apply] <;> simp
  · convert (((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1))).neg using 1
    · funext s; simp; ring
    · ring
  · convert (((h1 2).mul (h2 0)).sub ((h1 0).mul (h2 2))).neg using 1
    · funext s; simp; ring
    · ring
  · convert (((h1 0).mul (h2 1)).sub ((h1 1).mul (h2 0))).neg using 1
    · funext s; simp; ring
    · ring

/-- Statement 6, moment: the rate of `r × p`. -/
theorem moment_of_momentum_rate (r p : ℝ → Fin 3 → ℝ) (t : ℝ) (v F : Fin 3 → ℝ)
    (hr : ∀ i, HasDerivAt (fun s => r s i) (v i) t) (hp : ∀ i, HasDerivAt (fun s => p s i) (F i) t) (i : Fin 3) :
    HasDerivAt (fun s => (r s ⨯₃ p s) i) ((v ⨯₃ p t) i + (r t ⨯₃ F) i) t := by
  fin_cases i <;> simp only [cross_apply] <;> simp
  · convert ((hr 1).mul (hp 2)).sub ((hr 2).mul (hp 1)) using 1; ring
  · convert ((hr 2).mul (hp 0)).sub ((hr 0).mul (hp 2)) using 1; ring
  · convert ((hr 0).mul (hp 1)).sub ((hr 1).mul (hp 0)) using 1; ring

end

end AbstractPhysics.ClassicalPhysics.Electromagnetism

namespace AbstractPhysics.ClassicalPhysics.Electromagnetism

section

open Matrix

/-- The curl of a field from the values `J i j = ∂_j F_i`. -/
def curlJ (J : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![J 2 1 - J 1 2, J 0 2 - J 2 0, J 1 0 - J 0 1]

/-- The divergence of the stress `T_ij = ρ(X_iX_j − ½δ_ij|X|²) + H(Y_iY_j − ½δ_ij|Y|²)` when `ρ`
and `H` vary in space: the part with the derivatives of the fields and the part with the gradients
of the coefficients. -/
noncomputable def stressDivBackground (ρ H : ℝ) (X Y gρ gH : Fin 3 → ℝ) (JX JY : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (∑ j, (ρ * (JX i j * X j + X i * JX j j - X j * JX j i)
      + H * (JY i j * Y j + Y i * JY j j - Y j * JY j i)))
  + (∑ j, (gρ j * (X i * X j) + gH j * (Y i * Y j))) - gρ i * (X ⬝ᵥ X) / 2 - gH i * (Y ⬝ᵥ Y) / 2

theorem energy_balance_with_sources (ρ H ρt Ht γ : ℝ) (X Y Xt Yt cX cHY C : Fin 3 → ℝ) (h1 : Yt = cX)
    (h2 : ρ • Xt = -ρt • X - cHY + γ • C) :
    ρt / 2 * (X ⬝ᵥ X) + ρ * (X ⬝ᵥ Xt) + Ht / 2 * (Y ⬝ᵥ Y) + H * (Y ⬝ᵥ Yt)
      = (-(ρt / 2) * (X ⬝ᵥ X) + Ht / 2 * (Y ⬝ᵥ Y)) + (H * (Y ⬝ᵥ cX) - X ⬝ᵥ cHY) + γ * (C ⬝ᵥ X) := by
  have h3 : ρ * (X ⬝ᵥ Xt) = X ⬝ᵥ (ρ • Xt) := by rw [dotProduct_smul, smul_eq_mul]
  rw [h3, h2, h1, dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_comm X C]
  ring

theorem momentum_balance_background (ρ H γ ρc : ℝ) (X Y gρ gH C ρXt : Fin 3 → ℝ) (JX JY : Fin 3 → Fin 3 → ℝ)
    (hX : ρXt = -(H • curlJ JY + gH ⨯₃ Y) + γ • C)
    (hdivY : JY 0 0 + JY 1 1 + JY 2 2 = 0)
    (hdivX : ρ * (JX 0 0 + JX 1 1 + JX 2 2) + gρ ⬝ᵥ X = -(γ * ρc)) (i : Fin 3) :
    -((ρXt ⨯₃ Y) i) - ρ * (X ⨯₃ curlJ JX) i
      = stressDivBackground ρ H X Y gρ gH JX JY i
        + ((X ⬝ᵥ X) / 2 * gρ i - (Y ⬝ᵥ Y) / 2 * gH i)
        + γ * ρc * X i - γ * (C ⨯₃ Y) i := by
  subst hX
  have hd : gρ ⬝ᵥ X = gρ 0 * X 0 + gρ 1 * X 1 + gρ 2 * X 2 := by simp [dotProduct, Fin.sum_univ_three]
  rw [hd] at hdivX
  fin_cases i <;>
    simp [stressDivBackground, cross_apply, curlJ, dotProduct, Fin.sum_univ_three, vecHead, vecTail]
  · linear_combination (-(H * Y 0)) * hdivY + (-(X 0)) * hdivX
  · linear_combination (-(H * Y 1)) * hdivY + (-(X 1)) * hdivX
  · linear_combination (-(H * Y 2)) * hdivY + (-(X 2)) * hdivX

theorem scalar_stress_divergence (K : ℝ) (gs : Fin 3 → ℝ) (Hs : Fin 3 → Fin 3 → ℝ)
    (hsym : ∀ i j, Hs i j = Hs j i) (i : Fin 3) :
    (∑ j, K * (Hs i j * gs j + gs i * Hs j j)) - K * ∑ k, gs k * Hs k i
      = K * gs i * (Hs 0 0 + Hs 1 1 + Hs 2 2) := by
  have h01 := hsym 0 1; have h02 := hsym 0 2; have h12 := hsym 1 2
  fin_cases i <;> simp [Fin.sum_univ_three, h01, h02, h12] <;> ring

theorem joint_momentum_balance (K g ρm R lap : ℝ) (gs : Fin 3 → ℝ) (heq : -K * lap = g * ρm + R) (i : Fin 3) :
    R * gs i = -(K * gs i * lap) - g * ρm * gs i := by
  have : R = -K * lap - g * ρm := by linarith
  rw [this]; ring

theorem lorentz_power (q : ℝ) (v E B : Fin 3 → ℝ) : v ⬝ᵥ (q • (E + v ⨯₃ B)) = q * (v ⬝ᵥ E) := by
  simp [dotProduct, cross_apply, Fin.sum_univ_three, vecHead, vecTail]; ring

/-- A particle with energy `K(p)`, `ṙ = ∂K/∂p = v`, under `ṗ = q(E + v×B) + f`: the rate of `K` along
the motion, `v·ṗ`, is `q v·E + v·f`. -/
theorem particle_energy_rate (q : ℝ) (v E B f pt : Fin 3 → ℝ) (hp : pt = q • (E + v ⨯₃ B) + f) :
    v ⬝ᵥ pt = q * (v ⬝ᵥ E) + v ⬝ᵥ f := by
  rw [hp, dotProduct_add, lorentz_power]

/-- When the momentum is along the rate of place (`p = μ v`), `ṙ×p = 0`: the rate of `r×p` is the moment of the force. -/
theorem moment_rate_isotropic (μ : ℝ) (v : Fin 3 → ℝ) : v ⨯₃ (μ • v) = 0 := by
  ext i; fin_cases i <;> simp [cross_apply, vecHead, vecTail] <;> ring

end

end AbstractPhysics.ClassicalPhysics.Electromagnetism

namespace AbstractPhysics.ClassicalPhysics.Electromagnetism

section

open Finset Matrix

/-- `stressDivBackground` is the divergence of the stress. -/
theorem stress_divergence (ρ H : E3 → ℝ) (X Y : E3 → Fin 3 → ℝ) (x gρ gH : E3) (JX JY : Fin 3 → Fin 3 → ℝ)
    (hρ : ∀ j, HasLineDerivAt ℝ ρ (gρ j) x (e j)) (hH : ∀ j, HasLineDerivAt ℝ H (gH j) x (e j))
    (hX : ∀ i j, HasLineDerivAt ℝ (fun y => X y i) (JX i j) x (e j))
    (hY : ∀ i j, HasLineDerivAt ℝ (fun y => Y y i) (JY i j) x (e j)) (i : Fin 3) :
    ∃ d : Fin 3 → ℝ, (∀ j, HasLineDerivAt ℝ (fun y => stressT (ρ y) (H y) (X y) (Y y) i j) (d j) x (e j)) ∧
      ∑ j, d j = stressDivBackground (ρ x) (H x) (X x) (Y x) gρ gH JX JY i := by
  refine ⟨fun j => gρ j * (X x i * X x j - (if i = j then (X x 0 * X x 0 + X x 1 * X x 1 + X x 2 * X x 2) / 2 else 0))
      + ρ x * (JX i j * X x j + X x i * JX j j - (if i = j then (X x 0 * JX 0 j + X x 1 * JX 1 j + X x 2 * JX 2 j) else 0))
      + (gH j * (Y x i * Y x j - (if i = j then (Y x 0 * Y x 0 + Y x 1 * Y x 1 + Y x 2 * Y x 2) / 2 else 0))
      + H x * (JY i j * Y x j + Y x i * JY j j - (if i = j then (Y x 0 * JY 0 j + Y x 1 * JY 1 j + Y x 2 * JY 2 j) else 0))), ?_, ?_⟩
  · intro j
    have a := hρ j; have b := hH j
    have c := fun k => hX k j; have d := fun k => hY k j
    unfold HasLineDerivAt at a b c d ⊢
    by_cases hij : i = j
    · have := (a.mul (((c i).mul (c j)).sub ((((c 0).mul (c 0)).add ((c 1).mul (c 1))).add ((c 2).mul (c 2)) |>.div_const 2))).add
        (b.mul (((d i).mul (d j)).sub ((((d 0).mul (d 0)).add ((d 1).mul (d 1))).add ((d 2).mul (d 2)) |>.div_const 2)))
      simp only [stressT, hij, ite_true]
      subst hij
      convert this using 1
      simp; ring
    · have := (a.mul ((c i).mul (c j))).add (b.mul ((d i).mul (d j)))
      simp only [stressT, hij, ite_false, sub_zero]
      convert this using 1
      simp
  · fin_cases i <;> simp [stressDivBackground, dotProduct, Fin.sum_univ_three] <;> ring

/-- the bracket of the energy balance is the divergence of `H X×Y` (= -P). -/
theorem energy_flux_divergence (H : ℝ) (X Y gH : Fin 3 → ℝ) (JX JY : Fin 3 → Fin 3 → ℝ) :
    H * (Y ⬝ᵥ curlJ JX) - X ⬝ᵥ (H • curlJ JY + gH ⨯₃ Y)
      = gH ⬝ᵥ (X ⨯₃ Y) + H * ((JX 1 0 * Y 2 + X 1 * JY 2 0 - JX 2 0 * Y 1 - X 2 * JY 1 0)
        + (JX 2 1 * Y 0 + X 2 * JY 0 1 - JX 0 1 * Y 2 - X 0 * JY 2 1)
        + (JX 0 2 * Y 1 + X 0 * JY 1 2 - JX 1 2 * Y 0 - X 1 * JY 0 2)) := by
  simp [curlJ, cross_apply, dotProduct, Fin.sum_univ_three, vecHead, vecTail]; ring

/-- Statement 6: the rate of `K(p) - g m σ(r,t)` along the motion, for any differentiable `K`. -/
theorem particle_total_energy_rate (K : (Fin 3 → ℝ) → ℝ) (σ : (Fin 3 → ℝ) × ℝ → ℝ) (r p : ℝ → Fin 3 → ℝ) (t q gm σt : ℝ)
    (v E B gs : Fin 3 → ℝ) (DK : (Fin 3 → ℝ) →L[ℝ] ℝ) (Dσ : (Fin 3 → ℝ) × ℝ →L[ℝ] ℝ)
    (hK : HasFDerivAt K DK (p t)) (hv : ∀ w, DK w = v ⬝ᵥ w)
    (hσ : HasFDerivAt σ Dσ (r t, t)) (hDσ : ∀ w s, Dσ (w, s) = gs ⬝ᵥ w + σt * s)
    (hr : HasDerivAt r v t) (hp : HasDerivAt p (q • (E + v ⨯₃ B) + gm • gs) t) :
    HasDerivAt (fun s => K (p s) - gm * σ (r s, s)) (q * (v ⬝ᵥ E) - gm * σt) t := by
  have h1 := hK.comp_hasDerivAt t hp
  have h0 : HasDerivAt (fun s => (r s, s)) (v, (1 : ℝ)) t := hr.prodMk (hasDerivAt_id t)
  have h2 := (HasFDerivAt.comp_hasDerivAt (f := fun s => (r s, s)) t hσ h0).const_mul gm
  refine (h1.sub h2).congr_deriv ?_
  rw [hv, hDσ, particle_energy_rate q v E B (gm • gs) _ rfl, dotProduct_smul, dotProduct_comm v gs, smul_eq_mul]; ring

end

end AbstractPhysics.ClassicalPhysics.Electromagnetism
