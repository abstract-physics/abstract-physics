import Mathlib

/-!
# Scale generation

Node of the theory: `AbstractStructure.Action`.
-/

namespace AbstractPhysics.AbstractStructure.Action

section

set_option linter.style.header false

open Matrix

variable {M Y : Type*} [Monoid M] [MulAction M Y]

/-- The ratio of a reading: if a positive reading `h` changes under each action by a factor `r g` that
does not depend on the state, the factor composes and is one at the identity. -/
theorem reading_ratio_multiplicative [Nonempty Y] (h : Y → ℝ) (hpos : ∀ y, 0 < h y) (r : M → ℝ)
    (hr : ∀ g y, h (g • y) = r g * h y) : (∀ g k, r (g * k) = r g * r k) ∧ r 1 = 1 := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  have hy : h y ≠ 0 := (hpos y).ne'
  constructor
  · intro g k
    have e := hr (g * k) y
    rw [mul_smul, hr g (k • y), hr k y] at e
    have : (r g * r k - r (g * k)) * h y = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hy
  · have e := hr 1 y
    rw [one_smul] at e
    have : (r 1 - 1) * h y = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · exact absurd h1 hy

/-- The state-dependent case: the ratio `r g y = h (g y) / h y` satisfies the cocycle law
`r (g k) y = r g (k y) · r k y`, with no global factor presumed. -/
theorem reading_ratio_cocycle (h : Y → ℝ) (hne : ∀ y, h y ≠ 0) (g k : M) (y : Y) :
    h ((g * k) • y) / h y = h (g • (k • y)) / h (k • y) * (h (k • y) / h y) := by
  rw [mul_smul]
  have := hne y
  have := hne (k • y)
  field_simp

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

set_option linter.style.header false

open Matrix

variable {G : Type*} [Group G]

/-- In the group branch two actions have equal ratios exactly when they differ by an element of the
kernel of the ratio. -/
theorem equal_ratio_iff_kernel (r : G →* ℝˣ) (g k : G) : r g = r k ↔ g⁻¹ * k ∈ r.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

set_option linter.style.header false

open Matrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gap of a candidate direction `b` over a closed subspace `K` (the span of the responses already
present): `Δ = ‖b − P b‖²`. It is the inner product of `b` with its part outside `K`, and it vanishes
exactly when `b` lies in `K`. -/
theorem direction_gap (K : Submodule ℝ E) [K.HasOrthogonalProjection] (b : E) :
    ‖b - K.starProjection b‖ ^ 2 = inner ℝ b (b - K.starProjection b) ∧
    (‖b - K.starProjection b‖ ^ 2 = 0 ↔ b ∈ K) := by
  constructor
  · have hm : K.starProjection b ∈ K := Submodule.starProjection_apply_mem K b
    have ho : inner ℝ (K.starProjection b) (b - K.starProjection b) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hm (K.sub_starProjection_mem_orthogonal b)
    have e : inner ℝ b (b - K.starProjection b)
        = inner ℝ (b - K.starProjection b) (b - K.starProjection b)
          + inner ℝ (K.starProjection b) (b - K.starProjection b) := by
      rw [← inner_add_left]; congr 1; abel
    rw [e, ho, add_zero, real_inner_self_eq_norm_sq]
  · rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
    constructor
    · intro h; exact Submodule.starProjection_eq_self_iff.mp h.symm
    · intro h; exact (Submodule.starProjection_eq_self_iff.mpr h).symm

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

set_option linter.style.header false

open Matrix

/-- The formal derivation `D = r ∂_r` on powers: `D (r^k) = k r^k` obeys the product rule on monomials,
negative powers included, with no limit taken. -/
theorem scale_derivation_leibniz {K : Type*} [Field K] (r : K) (hr : r ≠ 0) (i j : ℤ) :
    ((i + j : ℤ) : K) * r ^ (i + j) = ((i : K) * r ^ i) * r ^ j + r ^ i * ((j : K) * r ^ j) := by
  rw [zpow_add₀ hr]
  push_cast
  ring

/-- On the positive real branch it is the derivative in the logarithm: `r · d/dr (r^k) = k r^k`. -/
theorem scale_derivation_real (r : ℝ) (hr : r ≠ 0) (k : ℤ) :
    HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * r ^ (k - 1)) r ∧ r * ((k : ℝ) * r ^ (k - 1)) = (k : ℝ) * r ^ k := by
  refine ⟨hasDerivAt_zpow k r (Or.inl hr), ?_⟩
  rw [zpow_sub_one₀ hr]
  field_simp

/-- The recurrence of the formal exponential: coefficients with `(k + 1) F_{k+1} = X F_k` satisfy
`k! F_k = X^k F_0`. -/
theorem formal_exponential_recurrence {A : Type*} [Ring A] (X : A) (F : ℕ → A)
    (h : ∀ k : ℕ, ((k + 1 : ℕ) : A) * F (k + 1) = X * F k) (k : ℕ) :
    ((k.factorial : ℕ) : A) * F k = X ^ k * F 0 := by
  induction k with
  | zero => simp
  | succ n ih =>
    calc (((n + 1).factorial : ℕ) : A) * F (n + 1)
        = ((n.factorial : ℕ) : A) * (((n + 1 : ℕ) : A) * F (n + 1)) := by
          rw [Nat.factorial_succ, Nat.cast_mul, (Nat.cast_commute (n + 1) ((n.factorial : ℕ) : A)).eq,
            mul_assoc]
      _ = ((n.factorial : ℕ) : A) * (X * F n) := by rw [h n]
      _ = X * (((n.factorial : ℕ) : A) * F n) := by
          rw [← mul_assoc, (Nat.cast_commute n.factorial X).eq, mul_assoc]
      _ = X * (X ^ n * F 0) := by rw [ih]
      _ = X ^ (n + 1) * F 0 := by rw [← mul_assoc, ← pow_succ']

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

set_option linter.style.header false

open Matrix

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The three types in one statement. If `X² = ε` and the pair of functions `(c, s)` has the addition
laws `c (α + β) = c α c β + ε s α s β`, `s (α + β) = s α c β + c α s β`, then `G α = c α + s α X`
composes. -/
theorem three_types_group_law (X : A) (ε : ℝ) (hX : X * X = ε • (1 : A)) (c s : ℝ → ℝ)
    (hc : ∀ α β, c (α + β) = c α * c β + ε * (s α * s β))
    (hs : ∀ α β, s (α + β) = s α * c β + c α * s β) (α β : ℝ) :
    (c α • (1 : A) + s α • X) * (c β • (1 : A) + s β • X) = c (α + β) • (1 : A) + s (α + β) • X := by
  rw [hc, hs]
  simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, hX, smul_smul]
  module

/-- And it is generated by `X`: with `c' = ε s` and `s' = c`, `c' + s' X = X (c + s X)`. -/
theorem three_types_generation (X : A) (ε : ℝ) (hX : X * X = ε • (1 : A)) (c s : ℝ) :
    (ε * s) • (1 : A) + c • X = X * (c • (1 : A) + s • X) := by
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, hX, smul_smul]
  module

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

set_option linter.style.header false

open Matrix

variable {K : Type*} [Field K]

/-- The rational hyperbolic branch: `M = a I + b J` with `J = (0, D; 1, 0)` keeps the form
`diag (1, −D)` up to the factor `a² − D b²`. -/
theorem hyperbolic_branch_form (D a b : K) :
    (!![a, D * b; b, a] : Matrix (Fin 2) (Fin 2) K)ᵀ * !![1, 0; 0, -D] * !![a, D * b; b, a]
      = (a ^ 2 - D * b ^ 2) • (!![1, 0; 0, -D] : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Its law of composition and its inverse. -/
theorem hyperbolic_branch_compose (D a b a' b' : K) :
    (!![a, D * b; b, a] : Matrix (Fin 2) (Fin 2) K) * !![a', D * b'; b', a']
      = !![a * a' + D * b * b', D * (a * b' + b * a'); a * b' + b * a', a * a' + D * b * b'] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem hyperbolic_branch_inverse (D a b : K) (h : a ^ 2 - D * b ^ 2 = 1) :
    (!![a, D * b; b, a] : Matrix (Fin 2) (Fin 2) K) * !![a, D * (-b); -b, a] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination h | linear_combination -h | ring

/-- A matrix that commutes with `J` has this form. -/
theorem commuting_with_J (D : K) (N : Matrix (Fin 2) (Fin 2) K)
    (h : N * !![0, D; 1, 0] = !![0, D; 1, 0] * N) : N = !![N 0 0, D * N 1 0; N 1 0, N 0 0] := by
  have h00 := congrFun (congrFun h 0) 0
  have h10 := congrFun (congrFun h 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> first | exact h00 | exact h10

/-- The rational parametrization: for `t` with `D t² ≠ 1`, the pair
`a = (1 + D t²) / (1 − D t²)`, `b = 2 t / (1 − D t²)` lies on the branch, and `t = b / (a + 1)`. -/
theorem hyperbolic_parametrization (D t : K) (h : 1 - D * t ^ 2 ≠ 0) [NeZero (2 : K)] :
    ((1 + D * t ^ 2) / (1 - D * t ^ 2)) ^ 2 - D * (2 * t / (1 - D * t ^ 2)) ^ 2 = 1 ∧
    (2 * t / (1 - D * t ^ 2)) / ((1 + D * t ^ 2) / (1 - D * t ^ 2) + 1) = t := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  constructor
  · field_simp
    ring
  · have e : (1 + D * t ^ 2) / (1 - D * t ^ 2) + 1 = 2 / (1 - D * t ^ 2) := by
      field_simp
      ring
    rw [e, div_div_div_cancel_right₀ h, mul_div_cancel_left₀ t h2]

/-- The branch is closed under composition: the composite of two points has
`a''² − D b''² = (a² − D b²)(a'² − D b'²)`. -/
theorem hyperbolic_branch_closed (D a b a' b' : K) :
    (a * a' + D * b * b') ^ 2 - D * (a * b' + b * a') ^ 2 = (a ^ 2 - D * b ^ 2) * (a' ^ 2 - D * b' ^ 2) := by
  ring

/-- The converse of the parametrization: a point of the branch with `a ≠ −1` comes from the parameter
`t = b / (a + 1)`, for which `1 − D t² = 2 / (a + 1)` is not nought. -/
theorem hyperbolic_parametrization_converse (D a b : K) [NeZero (2 : K)] (h : a ^ 2 - D * b ^ 2 = 1)
    (ha : a + 1 ≠ 0) :
    1 - D * (b / (a + 1)) ^ 2 = 2 / (a + 1) ∧
    a = (1 + D * (b / (a + 1)) ^ 2) / (1 - D * (b / (a + 1)) ^ 2) ∧
    b = 2 * (b / (a + 1)) / (1 - D * (b / (a + 1)) ^ 2) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne 2
  have e1 : 1 - D * (b / (a + 1)) ^ 2 = 2 / (a + 1) := by
    field_simp
    linear_combination h
  have e2 : 1 + D * (b / (a + 1)) ^ 2 = 2 * a / (a + 1) := by
    field_simp
    linear_combination -h
  refine ⟨e1, ?_, ?_⟩
  · rw [e1, e2]; field_simp
  · rw [e1]; field_simp

/-- The parameters compose as `(t + t') / (1 + D t t')`: the half-angle form of the law of composition
(the hyperbolic counterpart of the earlier law for rational turnings). -/
theorem hyperbolic_parameter_compose (D t t' : K) (h : 1 - D * t ^ 2 ≠ 0) (h' : 1 - D * t' ^ 2 ≠ 0)
    (hs : 1 + D * t * t' ≠ 0) :
    ((1 + D * t ^ 2) / (1 - D * t ^ 2) * (2 * t' / (1 - D * t' ^ 2))
        + 2 * t / (1 - D * t ^ 2) * ((1 + D * t' ^ 2) / (1 - D * t' ^ 2)))
      = ((t + t') / (1 + D * t * t'))
        * ((1 + D * t ^ 2) / (1 - D * t ^ 2) * ((1 + D * t' ^ 2) / (1 - D * t' ^ 2))
          + D * (2 * t / (1 - D * t ^ 2)) * (2 * t' / (1 - D * t' ^ 2)) + 1) := by
  field_simp
  ring

/-- On the real branch the two eigenvalues are reciprocal: `(a + √D b)(a − √D b) = 1`. -/
theorem hyperbolic_eigenvalues_reciprocal (D a b : ℝ) (hD : 0 ≤ D) (h : a ^ 2 - D * b ^ 2 = 1) :
    (a + Real.sqrt D * b) * (a - Real.sqrt D * b) = 1 := by
  have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  nlinarith [hs]

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

set_option linter.style.header false

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- The change of the parameter of scale in the second principle: with `λ = e^σ`, `X_σ = λ X_λ` and
`∂_σ = λ ∂_λ`, the source is `K_σσ = λ² K_λλ + λ X_λ`. -/
theorem scale_parameter_change (lam : R) (X dX : Matrix n n R) :
    lam • (X + lam • dX) + (lam • X) * (lam • X) = lam ^ 2 • (dX + X * X) + lam • X := by
  simp only [smul_add, smul_mul_smul_comm, smul_smul, pow_two]
  abel

/-- The adjoint relative to a reference pairing, `X† = g₀⁻¹ Xᵀ g₀`, reverses products, and for a
symmetric pairing it is an involution. -/
theorem pairing_adjoint_mul (g gi X Z : Matrix n n R) (hg : g * gi = 1) :
    gi * (X * Z)ᵀ * g = (gi * Zᵀ * g) * (gi * Xᵀ * g) := by
  rw [Matrix.transpose_mul]
  calc gi * (Zᵀ * Xᵀ) * g = gi * Zᵀ * (1 : Matrix n n R) * Xᵀ * g := by
        simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = gi * Zᵀ * (g * gi) * Xᵀ * g := by rw [hg]
    _ = (gi * Zᵀ * g) * (gi * Xᵀ * g) := by simp only [Matrix.mul_assoc]

theorem pairing_adjoint_involution (g gi X : Matrix n n R) (hg : g * gi = 1) (hgi : gi * g = 1)
    (hs : gᵀ = g) : gi * (gi * Xᵀ * g)ᵀ * g = X := by
  have hsi : giᵀ = gi := by
    have h1 : giᵀ * g = 1 := by
      rw [← hs, ← Matrix.transpose_mul, hg, Matrix.transpose_one]
    calc giᵀ = giᵀ * (g * gi) := by rw [hg, Matrix.mul_one]
      _ = (giᵀ * g) * gi := by rw [Matrix.mul_assoc]
      _ = gi := by rw [h1, Matrix.one_mul]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs, hsi]
  calc gi * (g * (X * gi)) * g = (gi * g) * X * (gi * g) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [hgi, Matrix.one_mul, Matrix.mul_one]

/-- The rate of the pairing is twice the part of the generator that is symmetric relative to it:
`Xᵀ g₀ + g₀ X = g₀ (X + X†)`. -/
theorem pairing_rate_symmetric_part (g gi X : Matrix n n R) (hg : g * gi = 1) :
    Xᵀ * g + g * X = g * (X + gi * Xᵀ * g) := by
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hg, Matrix.one_mul]
  abel

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

set_option linter.style.header false

open Matrix

variable {A : Type*} [Ring A] [StarRing A]

/-- The split of the compatibility equation. For any anti-involution (the adjoint relative to a pairing
is one), with `X_a = S_a + W_a`, `S` self-adjoint and `W` skew: the skew part of the bracket
`[X_a, X_b]` is `[W_a, W_b] + [S_a, S_b]` — twice it is the bracket less its adjoint. -/
theorem bracket_skew_part (Sa Sb Wa Wb : A) (hSa : star Sa = Sa) (hSb : star Sb = Sb)
    (hWa : star Wa = -Wa) (hWb : star Wb = -Wb) :
    ((Sa + Wa) * (Sb + Wb) - (Sb + Wb) * (Sa + Wa))
        - star ((Sa + Wa) * (Sb + Wb) - (Sb + Wb) * (Sa + Wa))
      = 2 • ((Wa * Wb - Wb * Wa) + (Sa * Sb - Sb * Sa)) := by
  simp only [star_sub, star_mul, star_add, hSa, hSb, hWa, hWb]
  noncomm_ring

/-- The symmetric part of the same bracket: the bracket plus its adjoint is twice
`[W_a, S_b] + [S_a, W_b]`. -/
theorem bracket_symmetric_part (Sa Sb Wa Wb : A) (hSa : star Sa = Sa) (hSb : star Sb = Sb)
    (hWa : star Wa = -Wa) (hWb : star Wb = -Wb) :
    ((Sa + Wa) * (Sb + Wb) - (Sb + Wb) * (Sa + Wa))
        + star ((Sa + Wa) * (Sb + Wb) - (Sb + Wb) * (Sa + Wa))
      = 2 • ((Wa * Sb - Sb * Wa) + (Sa * Wb - Wb * Sa)) := by
  simp only [star_sub, star_mul, star_add, hSa, hSb, hWa, hWb]
  noncomm_ring

omit [StarRing A] in
/-- The change of parameter with a derivation: if `D` obeys the product rule on `λ X`, `D λ = 1`, and
`λ` commutes with `X`, then with `D_σ = λ D`:
`λ D (λ X) + (λ X)² = λ² (D X + X²) + λ X`. -/
theorem scale_parameter_change_derivation (D : A → A) (lam X : A)
    (hD : D (lam * X) = D lam * X + lam * D X) (h1 : D lam = 1) (hc : lam * X = X * lam) :
    lam * D (lam * X) + (lam * X) * (lam * X) = lam * lam * (D X + X * X) + lam * X := by
  rw [hD, h1, one_mul]
  have e : lam * X * (lam * X) = lam * lam * (X * X) := by
    rw [mul_assoc, ← mul_assoc X lam X, ← hc]
    simp only [mul_assoc]
  rw [e]
  noncomm_ring

end

end AbstractPhysics.AbstractStructure.Action

namespace AbstractPhysics.AbstractStructure.Action

section

set_option linter.style.header false

open Matrix

/-- The common construction: with `J` the exchange of the two axes, `H = diag (1, −1)` and the reference
form `diag (1, −1)`, the frame `F = (ch + sh J) · diag (e, e⁻¹)` with `ch² − sh² = 1` gives the pairing
`diag (e², −e⁻²)`: the first response does not enter it. -/
theorem common_construction_pairing (ch sh e : ℝ) (h : ch ^ 2 - sh ^ 2 = 1) :
    ((!![ch, sh; sh, ch] : Matrix (Fin 2) (Fin 2) ℝ) * !![e, 0; 0, e⁻¹])ᵀ * !![1, 0; 0, -1]
        * ((!![ch, sh; sh, ch] : Matrix (Fin 2) (Fin 2) ℝ) * !![e, 0; 0, e⁻¹])
      = !![e ^ 2, 0; 0, -(e⁻¹) ^ 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination (e ^ 2) * h | linear_combination (-(e⁻¹) ^ 2) * h | ring

/-- Its generator, in general: for a frame `F = C E` with rates `α' J C E` of the first factor and
`β' C H E` of the second, `(dF) F⁻¹ = α' J + β' C H C⁻¹`. -/
theorem two_response_generator {n : Type*} [Fintype n] [DecidableEq n] (J C H E Ei Ci : Matrix n n ℝ)
    (hE : E * Ei = 1) (hC : C * Ci = 1) (a' b' : ℝ) :
    (a' • (J * C * E) + b' • (C * H * E)) * (Ei * Ci) = a' • J + b' • (C * H * Ci) := by
  have t1 : J * C * E * (Ei * Ci) = J := by
    rw [Matrix.mul_assoc (J * C), ← Matrix.mul_assoc E, hE, Matrix.one_mul, Matrix.mul_assoc, hC,
      Matrix.mul_one]
  have t2 : C * H * E * (Ei * Ci) = C * H * Ci := by
    rw [Matrix.mul_assoc (C * H), ← Matrix.mul_assoc E, hE, Matrix.one_mul]
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, t1, t2]

/-- The two factors of the common construction and their inverses. -/
theorem common_construction_inverses (ch sh e : ℝ) (h : ch ^ 2 - sh ^ 2 = 1) (he : e ≠ 0) :
    (!![ch, sh; sh, ch] : Matrix (Fin 2) (Fin 2) ℝ) * !![ch, -sh; -sh, ch] = 1 ∧
    (!![e, 0; 0, e⁻¹] : Matrix (Fin 2) (Fin 2) ℝ) * !![e⁻¹, 0; 0, e] = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | linear_combination h | ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, he]

/-- The two generators square to the identity; relative to the reference form `diag (1, −1)` the
exchange `J` is skew and `H` is self-adjoint: equal squares do not identify the two actions. -/
theorem common_construction_generators :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 1, 0] = 1 ∧
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 0, -1] = 1 ∧
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![1, 0; 0, -1]
      = -(!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![1, 0; 0, -1]
      = !![1, 0; 0, -1] := by
  have tJ : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![0, 1; 1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have tH : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![1, 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [tJ, tH]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- The test of a single scalar: if two responses are functions of one scalar, `α = f ∘ σ`,
`β = g ∘ σ`, their differentials are dependent — the determinant of their rates in two coordinates
vanishes. -/
theorem single_scalar_wedge (f' g' σt σx : ℝ) :
    (f' * σt) * (g' * σx) - (f' * σx) * (g' * σt) = 0 := by ring

end

end AbstractPhysics.AbstractStructure.Action
