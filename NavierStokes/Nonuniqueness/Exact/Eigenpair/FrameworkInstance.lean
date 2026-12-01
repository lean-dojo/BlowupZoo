/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Profile.FrameworkInstance
public import NavierStokes.Nonuniqueness.Exact.Eigenpair.Coercivity
public import PDE.Fluid.NavierStokes.Nonuniqueness.BallCorrection
public import PDE.Fluid.NavierStokes.Selfsimilar.GraphDomain

/-!
# Remark 7 of Hou, Wang and Yang: Assumption 2 in the setting of Proposition 2

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, (4.9) and the lines after
(4.10), p. 30:

> `L₁^v v := (-η₁ - ½ - λ̄ - λ_con) v - ½ P_v̄(x·∇v) - P_v̄ Δv`
> `  + P_v̄ Π(Ũ·∇v + v·∇U + v·(Q_a + Q₊))`, `L₂^v v := -P_v̄ Π(v·Q)`. […]
> `⟨L₁^v v, v⟩ ≥ (¼ - η₁ - λ̄ - |λ_con|) ‖v‖₂² + ‖∇v‖₂² - |⟨v·∇U, v⟩|`,
> ensuring coercivity for sufficiently small `‖∇U‖_{L²}` and `|λ_con|`.

## Motivation

Remark 7 says that Assumption 2 is verified. For the eigenpair the coercive operator `L₁^v`
contains the terms with `U`, `λ̄` and `λ_con`. With which constant is it coercive on a ball,
and how small must `‖∇U‖₂` be?

## The idea

On a ball `B(0, ρ)` the form of `L₁^v` is the similarity form at `Ū` with the compensation `Q`
(the form of `L₁^U`), plus the whole-space forms `⟨(U·∇)v + (v·∇)U, w⟩ - (λ̄ + λ_con) ⟨v, w⟩` at
the zero extensions. The first part is at least `(¼ - η₁) ‖v‖₂² + ‖∇v‖₂²` ((4.5)). By (4.54),
`|⟨(U·∇)v + (v·∇)U, v⟩| ≤ γ (‖v‖₂² + ‖∇v‖₂²)` with `γ = ‖∇U‖₂ / (2π√3)`, and
`-λ_con ≥ -|λ_con|`. So the form is at least
`(¼ - η₁ - λ̄ - |λ_con| - γ) ‖v‖₂² + (1 - γ) ‖∇v‖₂²`. The projections `P_v̄ Π` do not appear: the
forms are tested with fields of the constrained space.

## Main results

* `eigenForm`, `eigenForm_apply`: the form of `L₁^v` on a ball.
* `eigenForm_lower_bound` (all balls, all fields): the lower bound above.
* `aprioriBounds` (all balls, all subspaces of `H¹₀(B)³`, all admissible constants):
  Assumption 2 for `L₁^v` and `L₂^v`, with `K₁ ≤ min(¼ - η₁ - λ̄ - lcon - γ, 1 - γ)`,
  `γ = g / (2π√3)`, `g ≥ ‖∇U‖₂`, `lcon ≥ |λ_con|`.

## Readings

* The space `H₁` is any subspace of `H¹₀(B)³`; the paper takes the divergence-free fields of
  the odd class that are orthogonal to `v̄`.
* The printed lower bound keeps `|⟨v·∇U, v⟩|` as a term. Here it is bounded by (4.54), which
  gives an explicit coercivity constant.

## Relations

Uses `Profile.aprioriBounds` for the maps `ι`, `j`, `L₂` (`Profile.truncatedEmbedding`,
`Profile.exponentInclusion`, `Profile.compensationOperator`), `abs_linearizedConvection_self_le`,
`lamCon`, `similarityPrincipalForm_lower_bound`, `norm_massCLM_zeroExtendBall` and
`norm_gradientCLM_zeroExtendBall`. The form of (4.48) that `Fields.exists_correction` uses is
`Fields.ballForm`, which also carries the finite-rank terms.

## What stays open

Assumption 4 for the eigenpair as a bound of an element of `L²`: the bound (4.58) of the load
is `Fields.abs_forcing_le`, a bound of a functional.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open PDE.Analysis.Evolution (restrictForm restrictForm_apply)
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Real

namespace NavierStokes.Nonuniqueness.Exact.Eigenpair

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {ρ : ℝ}

/-- **The form of `L₁^v`** of (4.9) on the ball `B(0, ρ)`: the similarity form at the background
`Ū` with the compensation `Q`, plus `⟨(U·∇)v + (v·∇)U, w⟩ - (λ̄ + λ_con) ⟨v, w⟩` at the zero
extensions of `v` and `w`. -/
def eigenForm (ρ : ℝ) (b : Fin 3 → W^{1,∞}(Metric.ball (0 : ℝ^3) ρ))
    (Q : Fin 3 → Fin 3 → DerivLp 3 ∞ (Metric.ball (0 : ℝ^3) ρ)) (U vbar : H) (lambdabar : ℝ) :
    H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3) →L[ℝ] StrongDual ℝ (H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) :=
  similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball b Q +
    (Stationary.convectionTrilinear U + Stationary.convectionTrilinear.flip U -
      (lambdabar + lamCon U vbar) • Selfsimilar.massForm).bilinearComp
        (zeroExtendBall ρ) (zeroExtendBall ρ)

/-- Evaluation of `eigenForm`. -/
theorem eigenForm_apply (b : Fin 3 → W^{1,∞}(Metric.ball (0 : ℝ^3) ρ))
    (Q : Fin 3 → Fin 3 → DerivLp 3 ∞ (Metric.ball (0 : ℝ^3) ρ)) (U vbar : H) (lambdabar : ℝ)
    (u w : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) :
    eigenForm ρ b Q U vbar lambdabar u w =
      similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball b Q u w +
        (Stationary.convectionTrilinear U (zeroExtendBall ρ u) (zeroExtendBall ρ w) +
          Stationary.convectionTrilinear (zeroExtendBall ρ u) U (zeroExtendBall ρ w) -
          (lambdabar + lamCon U vbar) * ⟪Stationary.massCLM (zeroExtendBall ρ u),
            Stationary.massCLM (zeroExtendBall ρ w)⟫) := by
  simp only [eigenForm, Selfsimilar.massForm, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    smul_eq_mul]

/-- **The lower bound of `⟨L₁^v v, v⟩`**, p. 30, with (4.54) for the term `⟨v·∇U, v⟩`. Let `Ū` be
divergence-free with the compensation (4.71), `div U = 0`, `‖∇U‖₂ ≤ g` and `|λ_con| ≤ lcon`.
Then for every `v` of `H¹₀(B(0, ρ))³`, with `γ = g / (2π√3)`,

`(¼ - η₁ - λ̄ - lcon - γ) ‖v‖₂² + (1 - γ) ‖∇v‖₂² ≤ ⟨L₁^v v, v⟩`. -/
theorem eigenForm_lower_bound (b : Fin 3 → W^{1,∞}(Metric.ball (0 : ℝ^3) ρ))
    (Q : Fin 3 → Fin 3 → DerivLp 3 ∞ (Metric.ball (0 : ℝ^3) ρ)) {η₁ : ℝ}
    (hdiv : ∑ i, (b i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ)) (singleDerivIndex 3 i) = 0)
    (h471 : ∀ᵐ x ∂domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ), ∀ v : Fin 3 → ℝ,
      -η₁ * (∑ k, (v k) ^ 2) ≤ ∑ k, ∑ j,
        ((b k : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ)) (singleDerivIndex 3 j) + Q k j) x *
          v j * v k)
    {U vbar : H} (hU : Stationary.divergenceCLM U = 0) {lambdabar g lcon : ℝ}
    (hg : ‖Stationary.gradientCLM U‖ ≤ g) (hlcon : |lamCon U vbar| ≤ lcon)
    (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) :
    (1 / 4 - η₁ - lambdabar - lcon - g / (2 * π * √3)) * ‖ZeroBoundaryVectorSpace.toLp u‖ ^ 2 +
        (1 - g / (2 * π * √3)) * ‖ZeroBoundaryVectorSpace.gradient u‖ ^ 2 ≤
      eigenForm ρ b Q U vbar lambdabar u u := by
  have h3 : 0 < 2 * π * √3 := by positivity
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = g / (2 * π * √3) := ⟨_, rfl⟩
  have hSPF := similarityPrincipalForm_lower_bound Metric.isOpen_ball Metric.isBounded_ball b Q
    η₁ hdiv h471 u
  have h14 : (((3 : ℕ) : ℝ) - 2) / 4 = 1 / 4 := by norm_num
  rw [h14] at hSPF
  have h454 := abs_linearizedConvection_self_le hU (zeroExtendBall ρ u)
  rw [norm_massCLM_zeroExtendBall, norm_gradientCLM_zeroExtendBall] at h454
  have hA := sq_nonneg ‖ZeroBoundaryVectorSpace.toLp u‖
  have hB := sq_nonneg ‖ZeroBoundaryVectorSpace.gradient u‖
  have hγle : ‖Stationary.gradientCLM U‖ / (2 * π * √3) ≤ γ := by
    rw [hγ]
    exact div_le_div_of_nonneg_right hg h3.le
  have hX := (abs_le.mp (h454.trans (mul_le_mul_of_nonneg_right hγle (add_nonneg hA hB)))).1
  have hcon := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hlcon) hA
  have hmass : ⟪Stationary.massCLM (zeroExtendBall ρ u), Stationary.massCLM (zeroExtendBall ρ u)⟫ =
      ‖ZeroBoundaryVectorSpace.toLp u‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_massCLM_zeroExtendBall]
  have hEF := eigenForm_apply b Q U vbar lambdabar u u
  rw [hmass] at hEF
  rw [← hγ]
  linarith

attribute [local instance] Profile.innerProductSpaceTruncated

/-- **Remark 7: Assumption 2 in the setting of Proposition 2.** On the ball `B(0, ρ)`, let `Ū`
be a divergence-free background with the compensation (4.71), `div U = 0`, `‖∇U‖₂ ≤ g` and
`|λ_con| ≤ lcon`. For every subspace `K` of `H¹₀(B(0, ρ))³`, the inclusions
`K → L⁴(B)³ → L²(B)³`, the form of `L₁^v` on `K` and the operator `L₂^v` of (4.9) satisfy
Assumption 2, with every `K₀ ≥ 1`, every
`0 < K₁ ≤ min(¼ - η₁ - λ̄ - lcon - γ, 1 - γ)`, `γ = g / (2π√3)`, and every `K₂ > 0` that is at
least the operator norm of `L₂^v`. -/
theorem aprioriBounds (b : Fin 3 → W^{1,∞}(Metric.ball (0 : ℝ^3) ρ))
    (Q : Fin 3 → Fin 3 → DerivLp 3 ∞ (Metric.ball (0 : ℝ^3) ρ)) {η₁ : ℝ}
    (hdiv : ∑ i, (b i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ)) (singleDerivIndex 3 i) = 0)
    (h471 : ∀ᵐ x ∂domainMeasure 3 (Metric.ball (0 : ℝ^3) ρ), ∀ v : Fin 3 → ℝ,
      -η₁ * (∑ k, (v k) ^ 2) ≤ ∑ k, ∑ j,
        ((b k : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ)) (singleDerivIndex 3 j) + Q k j) x *
          v j * v k)
    {U vbar : H} (hU : Stationary.divergenceCLM U = 0) {lambdabar g lcon : ℝ}
    (hg : ‖Stationary.gradientCLM U‖ ≤ g) (hlcon : |lamCon U vbar| ≤ lcon)
    (K : Submodule ℝ (H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) {c : Framework.Constants}
    (hK₀ : 1 ≤ c.K₀) (hK₁ : 0 < c.K₁)
    (hK₁' : c.K₁ ≤ min (1 / 4 - η₁ - lambdabar - lcon - g / (2 * π * √3))
      (1 - g / (2 * π * √3)))
    (hK₂ : 0 < c.K₂) (hK₂' : ‖Profile.compensationOperator Q‖ ≤ c.K₂) :
    Framework.AprioriBounds (H₁ := K)
      (Profile.truncatedEmbedding Metric.isOpen_ball Metric.isBounded_ball K)
      (Profile.exponentInclusion Metric.isBounded_ball)
      (restrictForm (V := H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) K
        (eigenForm ρ b Q U vbar lambdabar))
      (Profile.compensationOperator Q) c where
  injective := (IncompressibleFlow.vectorL4Embedding_injective _
    (h10L4Inclusion_injective (by norm_num) (by norm_num) Metric.isOpen_ball
      Metric.isBounded_ball)).comp Subtype.val_injective
  compact := (IncompressibleFlow.vectorL4Embedding_isCompactOperator _
    (h10L4Inclusion_isCompactOperator (by norm_num) (by norm_num) Metric.isOpen_ball
      Metric.isBounded_ball)).comp_clm K.subtypeL
  K₀_pos := zero_lt_one.trans_le hK₀
  norm_embedding_le f := (Profile.norm_exponentInclusion_truncatedEmbedding_le Metric.isOpen_ball
    Metric.isBounded_ball K f).trans (le_mul_of_one_le_left (norm_nonneg f) hK₀)
  K₁_pos := hK₁
  K₁_mul_norm_sq_le f := by
    have h := eigenForm_lower_bound b Q hdiv h471 hU (lambdabar := lambdabar) hg hlcon
      (f : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))
    have hn := ZeroBoundaryVectorSpace.norm_sq (f : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))
    have hm1 := mul_le_mul_of_nonneg_right (hK₁'.trans (min_le_left _ _))
      (sq_nonneg ‖ZeroBoundaryVectorSpace.toLp (f : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖)
    have hm2 := mul_le_mul_of_nonneg_right (hK₁'.trans (min_le_right _ _))
      (sq_nonneg ‖ZeroBoundaryVectorSpace.gradient (f : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖)
    rw [restrictForm_apply, ← Submodule.norm_coe, hn]
    linarith
  K₂_pos := hK₂
  norm_L₂_le f := ((Profile.compensationOperator Q).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right hK₂' (norm_nonneg f))

end NavierStokes.Nonuniqueness.Exact.Eigenpair
