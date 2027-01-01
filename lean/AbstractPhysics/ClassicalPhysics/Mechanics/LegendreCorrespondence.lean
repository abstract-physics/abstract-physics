import Mathlib

/-!
# Legendre correspondence

Node of the theory: `ClassicalPhysics.Mechanics`.
-/

namespace AbstractPhysics.ClassicalPhysics.Mechanics

section

open Matrix

open scoped ComplexOrder MatrixOrder

/-- II.04.T01. Let `p = L' v` be the map to momenta and `φ` its inverse (regular case: `L' (φ p) = p`, `φ`
differentiable). Then `H p = p φ p − L (φ p)` has the derivative `φ p`: the rate is recovered from `H`. -/
theorem legendre_regular (L L' φ φ' : ℝ → ℝ) (hL : ∀ v, HasDerivAt L (L' v) v)
    (hφ : ∀ p, HasDerivAt φ (φ' p) p) (hinv : ∀ p, L' (φ p) = p) (p : ℝ) :
    HasDerivAt (fun p => p * φ p - L (φ p)) (φ p) p := by
  have h1 : HasDerivAt (fun p => p * φ p) (1 * φ p + p * φ' p) p := (hasDerivAt_id p).mul (hφ p)
  have h2 : HasDerivAt (fun p => L (φ p)) (L' (φ p) * φ' p) p := (hL (φ p)).comp p (hφ p)
  have h := h1.sub h2
  rw [hinv p] at h
  convert h using 1
  ring

/-- The dependence on the position: for `L` differentiable as a function of the pair (position, rate), with
derivative `L'`, and a differentiable `φ` with `L_v = p` along it, the derivative in the position of
`p φ − L (·, φ)` at a fixed momentum is minus the derivative of `L` in the position. -/
theorem legendre_position (L : ℝ × ℝ → ℝ) (L' : ℝ × ℝ →L[ℝ] ℝ) (φ : ℝ → ℝ) (φ' p q : ℝ)
    (hL : HasFDerivAt L L' (q, φ q)) (hφ : HasDerivAt φ φ' q) (hinv : L' (0, 1) = p) :
    HasDerivAt (fun x => p * φ x - L (x, φ x)) (-(L' (1, 0))) q := by
  have hpair : HasDerivAt (fun x : ℝ => (x, φ x)) ((1 : ℝ), φ') q := (hasDerivAt_id q).prodMk hφ
  have hcomp : HasDerivAt (fun x : ℝ => L (x, φ x)) (L' ((1 : ℝ), φ')) q := hL.comp_hasDerivAt q hpair
  have hlin : L' ((1 : ℝ), φ') = L' (1, 0) + φ' * L' (0, 1) := by
    have e : ((1 : ℝ), φ') = ((1 : ℝ), (0 : ℝ)) + φ' • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [e, map_add, map_smul, smul_eq_mul]
  have h := (hφ.const_mul p).sub hcomp
  convert h using 1
  rw [hlin, hinv]
  ring

/-- At one instant and one position: let `Lv` be the map to momenta, `φ` its inverse (both laws), `Lq` the
derivative of `L` in the position as a function of the rate; `H_p = φ` and `H_q = −Lq ∘ φ` by the two
statements above. Then the momentum is `Lv` of the rate of the position and its rate is `Lq` exactly when the
rate of the position is `H_p` and the rate of the momentum is `−H_q`. -/
theorem hamilton_iff_lagrange (Lv Lq φ : ℝ → ℝ) (h1 : ∀ v, φ (Lv v) = v) (h2 : ∀ p, Lv (φ p) = p)
    (p qdot pdot : ℝ) :
    (p = Lv qdot ∧ pdot = Lq qdot) ↔ (qdot = φ p ∧ pdot = -(-(Lq (φ p)))) := by
  constructor
  · rintro ⟨hp, hpd⟩
    have hq : qdot = φ p := by rw [hp, h1]
    exact ⟨hq, by rw [neg_neg, ← hq]; exact hpd⟩
  · rintro ⟨hq, hpd⟩
    have hp : p = Lv qdot := by rw [hq, h2]
    exact ⟨hp, by rw [neg_neg, ← hq] at hpd; exact hpd⟩

end

end AbstractPhysics.ClassicalPhysics.Mechanics

namespace AbstractPhysics.ClassicalPhysics.Mechanics

section

open Matrix Finset

open scoped ComplexOrder MatrixOrder

/-- II.04.T01, in one statement. `L` is differentiable as a function of the pair (position, rate) with
partial derivatives `Lq`, `Lv`; `φ` is a differentiable function of the pair (position, momentum) with
`Lv = p` along it. Then `H (q, p) = p φ − L (q, φ)` is differentiable as a function of the pair, with
derivative `−Lq` in the position and `φ` in the momentum. -/
theorem legendre_joint (L φ : ℝ × ℝ → ℝ) (Lq Lv : ℝ) (φ' : ℝ × ℝ →L[ℝ] ℝ) (q p : ℝ)
    (hL : HasFDerivAt L (Lq • ContinuousLinearMap.fst ℝ ℝ ℝ + Lv • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (q, φ (q, p)))
    (hφ : HasFDerivAt φ φ' (q, p)) (hinv : Lv = p) :
    HasFDerivAt (fun x : ℝ × ℝ => x.2 * φ x - L (x.1, φ x))
      ((-Lq) • ContinuousLinearMap.fst ℝ ℝ ℝ + φ (q, p) • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) := by
  have hsnd : HasFDerivAt (fun x : ℝ × ℝ => x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) := hasFDerivAt_snd
  have hfst : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (q, p) := hasFDerivAt_fst
  have h1 := hsnd.mul hφ
  have hpair : HasFDerivAt (fun x : ℝ × ℝ => (x.1, φ x))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod φ') (q, p) := hfst.prodMk hφ
  have h2 : HasFDerivAt (fun x : ℝ × ℝ => L (x.1, φ x))
      ((Lq • ContinuousLinearMap.fst ℝ ℝ ℝ + Lv • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod φ')) (q, p) := hL.comp (q, p) hpair
  have h := h1.sub h2
  convert h using 1
  ext <;> simp [hinv]

/-- II.04.T01, the three parts in one statement. `L` is differentiable everywhere as a function of the
pair (position, rate) with partial derivatives `Lq`, `Lv`; `φ` is differentiable everywhere as a function
of the pair (position, momentum) and is the inverse of the map to momenta at each position (both laws).
Then `H (q, p) = p φ − L (q, φ)` has the derivative `−Lq` in the position and `φ` in the momentum, and at
any instant the pair of Lagrange (`p = Lv`, `ṗ = Lq` at the rate `v`) holds exactly when the pair of
Hamilton does (`v` is the derivative of `H` in the momentum, `ṗ` is minus its derivative in the
position). -/
theorem legendre_correspondence (L φ Lq Lv : ℝ × ℝ → ℝ) (φ' : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (hL : ∀ x, HasFDerivAt L
      (Lq x • ContinuousLinearMap.fst ℝ ℝ ℝ + Lv x • ContinuousLinearMap.snd ℝ ℝ ℝ) x)
    (hφ : ∀ x, HasFDerivAt φ (φ' x) x)
    (hinv₁ : ∀ q p, Lv (q, φ (q, p)) = p) (hinv₂ : ∀ q v, φ (q, Lv (q, v)) = v) (q p v pdot : ℝ) :
    HasFDerivAt (fun x : ℝ × ℝ => x.2 * φ x - L (x.1, φ x))
      ((-Lq (q, φ (q, p))) • ContinuousLinearMap.fst ℝ ℝ ℝ
        + φ (q, p) • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, p) ∧
    ((p = Lv (q, v) ∧ pdot = Lq (q, v)) ↔ (v = φ (q, p) ∧ pdot = -(-Lq (q, φ (q, p))))) := by
  refine ⟨legendre_joint L φ _ _ (φ' (q, p)) q p (hL _) (hφ _) (hinv₁ q p), ?_⟩
  constructor
  · rintro ⟨hp, hd⟩
    have hv : v = φ (q, p) := by rw [hp, hinv₂]
    exact ⟨hv, by rw [← hv, hd]; ring⟩
  · rintro ⟨hv, hd⟩
    refine ⟨by rw [hv, hinv₁], ?_⟩
    rw [hd, hv]
    ring

end

end AbstractPhysics.ClassicalPhysics.Mechanics
