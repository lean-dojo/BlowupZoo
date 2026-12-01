/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Profile.ProfilePerturbation
public import NavierStokes.Nonuniqueness.Exact.Appendix.SobolevStrain
public import PDE.Fluid.NavierStokes.Nonuniqueness.BallConvection

/-!
# The refined bounds (4.41) to (4.44) of Hou, Wang and Yang at the exact profile

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 4.3, "Refined bounds at
the fixed point", p. 37:

> Testing (4.39) with `U₁` and using (4.23) gives
> `a^U ‖U₁‖₂² + b^U ‖∇U₁‖₂² - c^U ‖U₁‖₂ ‖∇U₁‖₂ ≤ ε_U ‖U₁‖₂` (4.42). If `a^U, b^U > 0` and
> `4 a^U b^U > (c^U)²`, completing the square gives, for `p, q ≥ 0`,
> `p ‖U₁‖₂ + q ‖∇U₁‖₂ ≤ J(a^U, b^U, c^U, ε_U; p, q)` (4.43). Since `U = (I + G^U) U₁`, (4.21)
> gives `‖U‖₂ ≤ (1 + Θ_φ^U) ‖U₁‖₂`, `‖∇U‖₂ ≤ Θ_∇φ^U ‖U₁‖₂ + ‖∇U₁‖₂` (4.44).

## Motivation

The invariant ball bounds `‖U₁‖` and `‖∇U₁‖` separately. The eigenpair problem needs sharper
information: how large can a combination `p ‖U₁‖ + q ‖∇U₁‖` be at the exact profile?

## The idea

At a fixed point the equation can be tested with the fixed point itself. The transport term
cancels, the linear part is bounded below by (4.23), and the remaining quadratic term is at most
`c^U ‖U₁‖ ‖∇U₁‖` by (4.40) and (4.41). This confines `(‖U₁‖, ‖∇U₁‖)` to an ellipse through the
origin, whose support function is `J`. The bound holds at every fixed point on every ball, so
it holds for the whole-space correction, their weak limit.

## Main results

* `abs_convectionTrilinear_le_scalar` (all real numbers), `abs_convectionTrilinear_le` (all
  divergence-free fields and all data): (4.40).
* `le_mul_of_cLower_le` (all real numbers): the scalar step from (4.40) to the coefficient `c^U` of
  (4.41). `abs_transport_le` (all ball data): the display after (4.41) on a ball.
* `quadratic_constraint` (all ball data): (4.42) at a solution of the ball problem.
* `add_le_J_of_quadratic_constraint` (all real numbers): (4.43), with `J` of `Constants/Defs.lean`.
* `exists_correction_refined` (all data with the stated bounds): the correction `U₁` of
  Proposition 1 with (4.43) for all `p, q ≥ 0`.
  `exists_correction_refined_of_sobolev` (all data with the stated bounds): the same, with
  the bound of the quadratic term proved from (4.40) and (4.41).
* `norm_add_G_le` (all data): the two bounds of (4.44).

## Readings

* (4.42) is proved on the balls and is not stated for the limit: the left side is not weakly
  lower semicontinuous because of the mixed term. Its consequence (4.43) is, for every
  `p, q ≥ 0`, and this is what the paper uses afterwards.
* The bound `|⟨(U₁ + U₂)·∇U₂, U₁⟩| ≤ c^U ‖U₁‖ ‖∇U₁‖` on the weighted ball is the hypothesis
  `h441` of `exists_correction_refined`. `abs_transport_le` proves it from (4.40) and
  `le_mul_of_cLower_le`; (4.40) uses Lemma 7 and Lemma 6.
* (4.40) is stated for whole-space fields. On a ball the transport term is the whole-space
  convection form at the zero extension of the field.

## Relations

`add_le_J_of_quadratic_constraint` is `PDE.Analysis.Variational.add_le_of_quadratic_constraint`. The
limit keeps (4.43) because `Profile.exists_correction` passes every bound that the fixed points
share. The cancellation (4.28) is `IncompressibleFlow.l4Convection_energy_eq_zero_of_sobolev`.

## What stays open

The bounds `Θ_φ` and `Θ_∇φ` of (4.21) for given fields are hypotheses here.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Matrix

namespace NavierStokes.Nonuniqueness.Exact.Profile

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

/-- **(4.43)**, p. 37: if `a x² + b y² - c x y ≤ ε x` with `b > 0` and `4 a b > c²`, then
`p x + q y ≤ J(a, b, c, ε; p, q)`. The paper states it for `p, q ≥ 0`; it holds for all `p`,
`q`. -/
theorem add_le_J_of_quadratic_constraint {a b c ε p q x y : ℝ} (hb : 0 < b) (hD : c ^ 2 < 4 * a * b)
    (hε : 0 ≤ ε)
    (h442 : a * x ^ 2 + b * y ^ 2 - c * x * y ≤ ε * x) : p * x + q * y ≤ J a b c ε p q :=
  PDE.Analysis.Variational.add_le_of_quadratic_constraint hb hD hε h442

/-- **The scalar step to (4.40)**, p. 37. Let `A`, `B` stand for `‖U₁‖²_{L⁴}`, `‖U₂‖²_{L⁴}`, bounded
by Lemma 6, and let `m ≤ Θ_φ x`, `g ≤ Θ_∇φ x` stand for `‖U₂‖₂`, `‖∇U₂‖₂`, bounded by (4.21) in
terms of `x = ‖U₁‖₂`; `y = ‖∇U₁‖₂`. Then `(1/√3) (g A + y B)` is at most the right side of
(4.40). -/
theorem abs_convectionTrilinear_le_scalar {K Θφ Θdφ x y m g A B : ℝ} (hK : 0 ≤ K) (hΘφ : 0 ≤ Θφ)
    (hΘdφ : 0 ≤ Θdφ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm0 : 0 ≤ m) (hg0 : 0 ≤ g)
    (hm : m ≤ Θφ * x) (hg : g ≤ Θdφ * x)
    (hA : A ≤ K * x ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ))
    (hB : B ≤ K * m ^ (1 / 2 : ℝ) * g ^ (3 / 2 : ℝ)) :
    1 / √3 * (g * A + y * B) ≤
      K / √3 * Θdφ * (x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ)) +
        K / √3 * (√Θφ * Θdφ ^ (3 / 2 : ℝ)) * (x ^ 2 * y) := by
  have hxh : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx _
  have hyh : 0 ≤ y ^ (3 / 2 : ℝ) := Real.rpow_nonneg hy _
  have hA0 : 0 ≤ K * x ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ) := by positivity
  have h1 : g * A ≤ K * Θdφ * (x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ)) := by
    calc g * A ≤ g * (K * x ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hA hg0
      _ ≤ Θdφ * x * (K * x ^ (1 / 2 : ℝ) * y ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hg hA0
      _ = K * Θdφ * (x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ)) := by
          rw [SobolevSpace.Inequalities.rpow_three_halves_eq_mul_rpow_half hx]
          ring
  have hm' : m ^ (1 / 2 : ℝ) ≤ √Θφ * x ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.mul_rpow hΘφ hx]
    exact Real.rpow_le_rpow hm0 hm (by norm_num)
  have hg' : g ^ (3 / 2 : ℝ) ≤ Θdφ ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ) := by
    rw [← Real.mul_rpow hΘdφ hx]
    exact Real.rpow_le_rpow hg0 hg (by norm_num)
  have hhalf : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.mul_self_sqrt hx
  have hxx : x ^ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ) = x ^ 2 := by
    rw [SobolevSpace.Inequalities.rpow_three_halves_eq_mul_rpow_half hx]
    calc x ^ (1 / 2 : ℝ) * (x * x ^ (1 / 2 : ℝ)) = x * (x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) := by
          ring
      _ = x ^ 2 := by rw [hhalf, sq]
  have h2 : y * B ≤ K * (√Θφ * Θdφ ^ (3 / 2 : ℝ)) * (x ^ 2 * y) := by
    calc y * B ≤ y * (K * m ^ (1 / 2 : ℝ) * g ^ (3 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hB hy
      _ ≤ y * (K * (√Θφ * x ^ (1 / 2 : ℝ)) * (Θdφ ^ (3 / 2 : ℝ) * x ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hm' hK) hg'
            (Real.rpow_nonneg hg0 _) (by positivity)) hy
      _ = K * (√Θφ * Θdφ ^ (3 / 2 : ℝ)) * (x ^ (1 / 2 : ℝ) * x ^ (3 / 2 : ℝ) * y) := by ring
      _ = _ := by rw [hxx]
  calc 1 / √3 * (g * A + y * B) ≤ 1 / √3 * (K * Θdφ * (x ^ (3 / 2 : ℝ) * y ^ (3 / 2 : ℝ)) +
        K * (√Θφ * Θdφ ^ (3 / 2 : ℝ)) * (x ^ 2 * y)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = _ := by ring

/-- **From (4.40) to (4.41)**, p. 37. On the energy ball `η x² + y² ≤ R²` one has
`x ≤ R / √η` and `√(x y) ≤ R / (√2 η^{1/4})`, so the right side of (4.40),

`K₄ / √3 Θ_∇φ (x y)^{3/2} + K₄ / √3 √Θ_φ Θ_∇φ^{3/2} x² y`,

is at most `c x y` for every `c` at least the right side `cLower` of (4.41). Here `x = ‖U₁‖₂`
and `y = ‖∇U₁‖₂`. -/
theorem le_mul_of_cLower_le {K₄ R η Θφ Θdφ c x y : ℝ} (hK₄ : 0 ≤ K₄) (hη : 0 < η) (hR : 0 ≤ R)
    (hΘdφ : 0 ≤ Θdφ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hball : η * x ^ 2 + y ^ 2 ≤ R ^ 2) (hc : cLower K₄ R η Θφ Θdφ ≤ c) :
    K₄ / √3 * Θdφ * (√(x * y) * (x * y)) + K₄ / √3 * (√Θφ * Θdφ ^ (3 / 2 : ℝ)) * (x ^ 2 * y) ≤
      c * x * y := by
  have hsη : 0 < √η := Real.sqrt_pos.mpr hη
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  -- `x ≤ R / √η`.
  have hxR : x ≤ R / √η := by
    rw [le_div_iff₀ hsη]
    refine abs_le_of_sq_le_sq' ?_ hR |>.2
    rw [mul_pow, Real.sq_sqrt hη.le]
    nlinarith [sq_nonneg y]
  -- `√(x y) ≤ R / (√2 η^{1/4})`, from `2 √η x y ≤ η x² + y²`.
  have hquarter : (η ^ (1 / 4 : ℝ)) ^ 2 = √η := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hη.le, Real.sqrt_eq_rpow]
    norm_num
  have hq0 : 0 < η ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hη _
  have hs2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  have hsxy : √(x * y) ≤ R / (√2 * η ^ (1 / 4 : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    refine abs_le_of_sq_le_sq' ?_ hR |>.2
    rw [mul_pow, mul_pow, Real.sq_sqrt hxy, Real.sq_sqrt two_pos.le, hquarter]
    nlinarith [sq_nonneg (√η * x - y), Real.sq_sqrt hη.le]
  have h3 : √(3 * η) = √3 * √η := Real.sqrt_mul (by norm_num) η
  have hs3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  have hA : 0 ≤ K₄ / √3 * Θdφ := by positivity
  have hB : 0 ≤ K₄ / √3 * (√Θφ * Θdφ ^ (3 / 2 : ℝ)) := by positivity
  calc
    _ ≤ K₄ / √3 * Θdφ * (R / (√2 * η ^ (1 / 4 : ℝ)) * (x * y)) +
        K₄ / √3 * (√Θφ * Θdφ ^ (3 / 2 : ℝ)) * (R / √η * (x * y)) := by
      refine add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hsxy hxy) hA) (mul_le_mul_of_nonneg_left ?_ hB)
      calc x ^ 2 * y = x * (x * y) := by ring
        _ ≤ R / √η * (x * y) := mul_le_mul_of_nonneg_right hxR hxy
    _ = cLower K₄ R η Θφ Θdφ * (x * y) := by
      unfold cLower
      rw [h3]
      have hηq : η ^ (1 / 4 : ℝ) * η ^ (1 / 4 : ℝ) = √η := by rw [← sq, hquarter]
      field_simp
      rw [← hηq]
      ring
    _ ≤ c * (x * y) := mul_le_mul_of_nonneg_right hc hxy
    _ = c * x * y := (mul_assoc _ _ _).symm

variable {F : Type*} [Fintype F] {Ubar EU : ℝ^3 → ℝ^3} {ρ₀ : ℝ}

/-- **(4.40)**, p. 37, for whole-space fields: for a divergence-free `U₁ ∈ H¹(ℝ³)³` and
`U₂ = G^U U₁`, with the bounds `Θ_φ`, `Θ_∇φ` of (4.21),

`|⟨(U₁ + U₂)·∇U₂, U₁⟩| ≤ K₄/√3 Θ_∇φ ‖U₁‖₂^{3/2} ‖∇U₁‖₂^{3/2} + K₄/√3 √Θ_φ Θ_∇φ^{3/2} ‖U₁‖₂² ‖∇U₁‖₂`.

"Integration by parts and (A.2)" is `Stationary.abs_convectionTrilinear_add_le`, and Lemma 6
bounds `‖Uᵢ‖²_{L⁴}`. -/
theorem abs_convectionTrilinear_le (P : BallProblems F Ubar EU ρ₀) {Θφ Θdφ : ℝ} (hΘφ : 0 ≤ Θφ)
    (hΘdφ : 0 ≤ Θdφ) (h421 : ∀ w : H, ‖Stationary.massCLM (P.G w)‖ ≤ Θφ * ‖Stationary.massCLM w‖)
    (h421' : ∀ w : H, ‖Stationary.gradientCLM (P.G w)‖ ≤ Θdφ * ‖Stationary.massCLM w‖) {U₁ : H}
    (hdiv : Stationary.divergenceCLM U₁ = 0) :
    |Stationary.convectionTrilinear (U₁ + P.G U₁) (P.G U₁) U₁| ≤
      SobolevSpace.Inequalities.sobolevProductConstantThree / √3 * Θdφ *
          (‖Stationary.massCLM U₁‖ ^ (3 / 2 : ℝ) * ‖Stationary.gradientCLM U₁‖ ^ (3 / 2 : ℝ)) +
        SobolevSpace.Inequalities.sobolevProductConstantThree / √3 *
          (√Θφ * Θdφ ^ (3 / 2 : ℝ)) *
          (‖Stationary.massCLM U₁‖ ^ 2 * ‖Stationary.gradientCLM U₁‖) :=
  (Stationary.abs_convectionTrilinear_add_le hdiv
    (divergenceCLM_finiteRankCorrection P.divergenceFree U₁)).trans
    (abs_convectionTrilinear_le_scalar
        SobolevSpace.Inequalities.sobolevProductConstantThree_pos.le hΘφ hΘdφ
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (h421 U₁) (h421' U₁)
      (Stationary.toReal_eLpNorm_four_representative_sq_le U₁)
      (Stationary.toReal_eLpNorm_four_representative_sq_le (P.G U₁)))

/-- **The display after (4.41)**, p. 37, on a ball: for a field `u` of the class in the energy
ball `η ‖u‖₂² + ‖∇u‖₂² ≤ R²`, and every `c` at least the right side `cLower` of (4.41) with
`K₄ = 2 / (3^{3/4} π)`, the transport term of the ball problem satisfies
`|⟨(U₁ + U₂)·∇U₂, U₁⟩| ≤ c ‖U₁‖₂ ‖∇U₁‖₂`.

The transport term of the ball is the whole-space convection form at the zero extension of
`u` (`transportPairing_reconstruction_eq_convectionTrilinear`); then (4.40) and
`le_mul_of_cLower_le`. -/
theorem abs_transport_le (P : BallProblems F Ubar EU ρ₀) {ρ : ℝ} (hρ : ρ₀ ≤ ρ) {u : Vb ρ}
    (hu : u ∈ evenSector ρ)
    {Θφ Θdφ η R c : ℝ} (hη : 0 < η) (hR : 0 ≤ R) (hΘφ : 0 ≤ Θφ) (hΘdφ : 0 ≤ Θdφ)
    (h421 : ∀ w : H, ‖Stationary.massCLM (P.G w)‖ ≤ Θφ * ‖Stationary.massCLM w‖)
    (h421' : ∀ w : H, ‖Stationary.gradientCLM (P.G w)‖ ≤ Θdφ * ‖Stationary.massCLM w‖)
    (hball : η * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
      ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤ R ^ 2)
    (hc : cLower SobolevSpace.Inequalities.sobolevProductConstantThree R η Θφ Θdφ ≤ c) :
    |ContinuousLinearMap.transportPairing
        (P.reconstruction ρ (solenoidalL4Embedding (P.inclusion ρ) u))
        (P.correctionGradient ρ (solenoidalL4Embedding (P.inclusion ρ) u))
        (solenoidalL4Embedding (P.inclusion ρ) u)| ≤
      c * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ *
        ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ := by
  rw [P.correctionGradient_eq ρ hρ u hu,
    transportPairing_reconstruction_eq_convectionTrilinear (P.inclusion ρ) (P.inclusion_ae ρ hρ)
      P.q P.Φ (P.qB ρ) (P.φB ρ) (P.gradB ρ) (P.qB_ae ρ hρ) (P.φB_ae ρ hρ) (P.gradB_ae ρ hρ) u _
      (P.reconstruction_ae ρ hρ u hu)]
  have h440 := abs_convectionTrilinear_le P hΘφ hΘdφ h421 h421' (divergenceCLM_zeroExtendBall u.2)
  rw [norm_massCLM_zeroExtendBall, norm_gradientCLM_zeroExtendBall] at h440
  have hx := norm_nonneg (ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))
  have hy :=
    norm_nonneg (ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))
  rw [← Real.mul_rpow hx hy,
    SobolevSpace.Inequalities.rpow_three_halves_eq_mul_rpow_half (mul_nonneg hx hy),
    ← Real.sqrt_eq_rpow, mul_comm (_ * _) (√_)] at h440
  exact h440.trans
      (le_mul_of_cLower_le SobolevSpace.Inequalities.sobolevProductConstantThree_pos.le hη hR
    hΘdφ hx hy hball hc)

/-- **(4.42)**, p. 37, at a solution of the ball problem (4.39): testing with the solution
itself, the transport term cancels by (4.28), the form is bounded below by its coercivity, and
the remaining quadratic term is at most `c ‖u‖ ‖∇u‖`, so
`a ‖u‖² + b ‖∇u‖² - c ‖u‖ ‖∇u‖ ≤ ε_U ‖u‖`. -/
theorem quadratic_constraint (P : BallProblems F Ubar EU ρ₀) {ρ : ℝ} (hρ : ρ₀ ≤ ρ) {u : Vb ρ}
    (hu : u ∈ evenSector ρ) {a b c εU : ℝ}
    (hcoercive : a * ‖ZeroBoundaryVectorSpace.toLp
        (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
      b * ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
        P.profileForm ρ u u)
    (hload : |P.load ρ u| ≤
      εU * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖)
    (h441 : |ContinuousLinearMap.transportPairing
        (P.reconstruction ρ (solenoidalL4Embedding (P.inclusion ρ) u))
        (P.correctionGradient ρ (solenoidalL4Embedding (P.inclusion ρ) u))
        (solenoidalL4Embedding (P.inclusion ρ) u)| ≤
      c * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ *
        ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖)
    (heq : ∀ v ∈ evenSector ρ, P.profileForm ρ u v +
      IncompressibleFlow.l4Convection (P.inclusion ρ)
        (P.reconstruction ρ (solenoidalL4Embedding (P.inclusion ρ) u))
        (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
      ContinuousLinearMap.transportPairing
        (P.reconstruction ρ (solenoidalL4Embedding (P.inclusion ρ) u))
        (P.correctionGradient ρ (solenoidalL4Embedding (P.inclusion ρ) u))
        (solenoidalL4Embedding (P.inclusion ρ) v) =
      -∫ x in Metric.ball (0 : ℝ^3) ρ, ⟪EU x, (ZeroBoundaryVectorSpace.toLp
        (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) : ℝ^3 → ℝ^3) x⟫) :
    a * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
      b * ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 -
      c * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ *
        ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ≤
      εU * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ := by
  have hcancel := IncompressibleFlow.l4Convection_energy_eq_zero_of_sobolev (P.inclusion ρ)
    (P.inclusion_ae ρ hρ) (P.reconstruction ρ (solenoidalL4Embedding (P.inclusion ρ) u))
    (P.advecting ρ u) (P.advecting_ae ρ hρ u hu) (P.advecting_div ρ hρ u hu)
    (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))
  have h := heq u hu
  rw [hcancel, add_zero, ← P.load_eq ρ hρ u] at h
  linarith [le_abs_self (P.load ρ u), neg_abs_le (ContinuousLinearMap.transportPairing
    (P.reconstruction ρ (solenoidalL4Embedding (P.inclusion ρ) u))
    (P.correctionGradient ρ (solenoidalL4Embedding (P.inclusion ρ) u))
    (solenoidalL4Embedding (P.inclusion ρ) u))]

/-- **The correction of Proposition 1 with the joint bound (4.43).** Under the hypotheses of
`exists_correction`, let the quadratic term of the ball problems be at most `c ‖u‖ ‖∇u‖` on the
weighted ball ((4.40) and (4.41)), with `4 a b > c²`. Then the correction `U₁` satisfies

`p ‖U₁‖₂ + q ‖∇U₁‖₂ ≤ J(a, b, c, ε_U; p, q)`  for all `p, q ≥ 0`.

Every fixed point on a ball satisfies (4.42), hence (4.43), and `exists_correction` passes
every such bound to the limit. -/
theorem exists_correction_refined (P : BallProblems F Ubar EU ρ₀)
    (hUbar : IsEvenAxisymmetric Ubar) (hUbarm : AEStronglyMeasurable Ubar volume)
    (hUbar2 : LocallyIntegrable (fun x ↦ ‖Ubar x‖ ^ 2) volume)
    (hres : WeakProfileResidual Ubar EU)
    {η₁ M₁ M₂ ΘQ G I εU a b c : ℝ} (h6 : ProfileBoundedMapping η₁ M₁ M₂ (M3 ΘQ G I) εU a b)
    (hεU : 0 ≤ εU) (hΘQ : 0 ≤ ΘQ) (hG : 0 ≤ G) (hI : 0 ≤ I) (hc : c ^ 2 < 4 * a * b)
    (h423 : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ,
      (1 / 4 - η₁ - M₂) *
          ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        (1 - M₁) *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
            P.profileForm ρ u u)
    (h465 : ∀ ρ, ρ₀ ≤ ρ → ∀ v ∈ evenSector ρ, |P.load ρ v| ≤
      εU * ‖ZeroBoundaryVectorSpace.toLp (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖)
    (h484 : ∀ ρ, ρ₀ ≤ ρ → ∀ c : F → ℝ,
      c ⬝ᵥ (Matrix.gram ℝ (P.qB ρ)) *ᵥ c ≤ ΘQ * ∑ j, c j ^ 2)
    (h486 : ∀ ρ, ρ₀ ≤ ρ →
      ∑ j, ‖ContinuousLinearMap.l2MatrixTransport (P.gradTop ρ j)‖ ^ 2 ≤ G ^ 2)
    (h485 : ∀ ρ, ρ₀ ≤ ρ → ∑ i, ∑ j,
      ‖ContinuousLinearMap.l2MatrixTransport (P.gradTop ρ j) (P.φB ρ i)‖ ^ 2 ≤ I ^ 2)
    (h441 : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ,
      a / b * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
          RU a b (M3 ΘQ G I) εU ^ 2 →
      |ContinuousLinearMap.transportPairing
          (P.reconstruction ρ (solenoidalL4Embedding (P.inclusion ρ) u))
          (P.correctionGradient ρ (solenoidalL4Embedding (P.inclusion ρ) u))
          (solenoidalL4Embedding (P.inclusion ρ) u)| ≤
        c * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖) :
    ∃ U₁ ∈ evenSectorH1,
      a / b * ‖Stationary.massCLM U₁‖ ^ 2 + ‖Stationary.gradientCLM U₁‖ ^ 2 ≤
        RU a b (M3 ΘQ G I) εU ^ 2 ∧
      (∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        p * ‖Stationary.massCLM U₁‖ + q * ‖Stationary.gradientCLM U₁‖ ≤ J a b c εU p q) ∧
      Stationary.divergenceCLM U₁ = 0 ∧
      ProfilePerturbationEquation Ubar EU (Stationary.representative (U₁ + P.G U₁)) := by
  obtain ⟨U₁, hS, hball, hfam, hdiv, heq⟩ := exists_correction P hUbar hUbarm hUbar2 hres h6
    hεU hΘQ hG hI h423 h465 h484 h486 h485
  refine ⟨U₁, hS, hball, hfam (J a b c εU) ?_, hdiv, heq⟩
  intro ρ hρ u hu hub hueq p q _ _
  refine add_le_J_of_quadratic_constraint h6.b_pos hc hεU
      (quadratic_constraint P hρ hu ?_ (h465 ρ hρ u hu) (h441 ρ hρ u hu hub) hueq)
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_right h6.a_le (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h6.b_le (sq_nonneg _))) (h423 ρ hρ u hu)

/-- **The correction of Proposition 1 with the joint bound (4.43), from (4.40) and (4.41).**
Under the hypotheses of `exists_correction`, let `Θ_φ`, `Θ_∇φ` be the bounds (4.21) of `G^U`,
and let `c ≥ cLower K₄ R_U η_U Θ_φ Θ_∇φ` with `K₄ = 2 / (3^{3/4} π)`, `η_U = a / b`, as in
(4.41), with `4 a b > c²`. Then the correction `U₁` satisfies

`p ‖U₁‖₂ + q ‖∇U₁‖₂ ≤ J(a, b, c, ε_U; p, q)`  for all `p, q ≥ 0`.

This is `exists_correction_refined` with its hypothesis on the quadratic term proved by
`abs_transport_le`. -/
theorem exists_correction_refined_of_sobolev (P : BallProblems F Ubar EU ρ₀)
    (hUbar : IsEvenAxisymmetric Ubar) (hUbarm : AEStronglyMeasurable Ubar volume)
    (hUbar2 : LocallyIntegrable (fun x ↦ ‖Ubar x‖ ^ 2) volume)
    (hres : WeakProfileResidual Ubar EU)
    {η₁ M₁ M₂ ΘQ G I εU a b c Θφ Θdφ : ℝ} (h6 : ProfileBoundedMapping η₁ M₁ M₂ (M3 ΘQ G I) εU a b)
    (hεU : 0 ≤ εU) (hΘQ : 0 ≤ ΘQ) (hG : 0 ≤ G) (hI : 0 ≤ I) (hc : c ^ 2 < 4 * a * b)
    (h423 : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ evenSector ρ,
      (1 / 4 - η₁ - M₂) *
          ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        (1 - M₁) *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
            P.profileForm ρ u u)
    (h465 : ∀ ρ, ρ₀ ≤ ρ → ∀ v ∈ evenSector ρ, |P.load ρ v| ≤
      εU * ‖ZeroBoundaryVectorSpace.toLp (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖)
    (h484 : ∀ ρ, ρ₀ ≤ ρ → ∀ c : F → ℝ,
      c ⬝ᵥ (Matrix.gram ℝ (P.qB ρ)) *ᵥ c ≤ ΘQ * ∑ j, c j ^ 2)
    (h486 : ∀ ρ, ρ₀ ≤ ρ →
      ∑ j, ‖ContinuousLinearMap.l2MatrixTransport (P.gradTop ρ j)‖ ^ 2 ≤ G ^ 2)
    (h485 : ∀ ρ, ρ₀ ≤ ρ → ∑ i, ∑ j,
      ‖ContinuousLinearMap.l2MatrixTransport (P.gradTop ρ j) (P.φB ρ i)‖ ^ 2 ≤ I ^ 2)
    (hΘφ : 0 ≤ Θφ) (hΘdφ : 0 ≤ Θdφ)
    (h421 : ∀ w : H, ‖Stationary.massCLM (P.G w)‖ ≤ Θφ * ‖Stationary.massCLM w‖)
    (h421' : ∀ w : H, ‖Stationary.gradientCLM (P.G w)‖ ≤ Θdφ * ‖Stationary.massCLM w‖)
    (h441 : cLower SobolevSpace.Inequalities.sobolevProductConstantThree
      (RU a b (M3 ΘQ G I) εU) (a / b) Θφ Θdφ ≤ c) :
    ∃ U₁ ∈ evenSectorH1,
      a / b * ‖Stationary.massCLM U₁‖ ^ 2 + ‖Stationary.gradientCLM U₁‖ ^ 2 ≤
        RU a b (M3 ΘQ G I) εU ^ 2 ∧
      (∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
        p * ‖Stationary.massCLM U₁‖ + q * ‖Stationary.gradientCLM U₁‖ ≤ J a b c εU p q) ∧
      Stationary.divergenceCLM U₁ = 0 ∧
      ProfilePerturbationEquation Ubar EU (Stationary.representative (U₁ + P.G U₁)) :=
  exists_correction_refined P hUbar hUbarm hUbar2 hres h6 hεU hΘQ hG hI hc h423 h465 h484 h486
    h485 fun _ hρ _ hu hball ↦ abs_transport_le P hρ hu (div_pos h6.a_pos h6.b_pos)
      (RU_nonneg h6.a_pos.le hεU) hΘφ hΘdφ h421 h421' hball h441

/-- **(4.44)**, p. 37: since `U = (I + G^U) U₁`, bounds `Θ_φ` and `Θ_∇φ` of `G^U` and `∇G^U` in
`L²` ((4.21)) give `‖U‖₂ ≤ (1 + Θ_φ) ‖U₁‖₂` and `‖∇U‖₂ ≤ Θ_∇φ ‖U₁‖₂ + ‖∇U₁‖₂`. -/
theorem norm_add_G_le (P : BallProblems F Ubar EU ρ₀) {Θφ Θdφ : ℝ}
    (h421 : ∀ w : H, ‖Stationary.massCLM (P.G w)‖ ≤ Θφ * ‖Stationary.massCLM w‖)
    (h421' : ∀ w : H, ‖Stationary.gradientCLM (P.G w)‖ ≤ Θdφ * ‖Stationary.massCLM w‖)
    (U₁ : H) :
    ‖Stationary.massCLM (U₁ + P.G U₁)‖ ≤ (1 + Θφ) * ‖Stationary.massCLM U₁‖ ∧
      ‖Stationary.gradientCLM (U₁ + P.G U₁)‖ ≤
        Θdφ * ‖Stationary.massCLM U₁‖ + ‖Stationary.gradientCLM U₁‖ := by
  constructor
  · rw [map_add]
    linarith [norm_add_le (Stationary.massCLM U₁) (Stationary.massCLM (P.G U₁)), h421 U₁]
  · rw [map_add]
    linarith [norm_add_le (Stationary.gradientCLM U₁) (Stationary.gradientCLM (P.G U₁)),
      h421' U₁]

end NavierStokes.Nonuniqueness.Exact.Profile
