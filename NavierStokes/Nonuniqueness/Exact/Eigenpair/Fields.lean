/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Eigenpair.EigenpairPerturbation
public import NavierStokes.Nonuniqueness.Exact.Eigenpair.Coercivity
public import PDE.Fluid.NavierStokes.Selfsimilar.GraphDomain
public import PDE.Spaces.Sobolev.Compactness.RellichKondrachov.Subcritical.ZeroTraceL4

/-!
# The fixed-point problem (4.48) of Hou, Wang and Yang from whole-space fields

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, Section 4.4, p. 38:

> Define the fixed-point map `T_R^v` by requiring its output `v₁* := T_R^v(v₁)` to satisfy
> `(L₀ - L_ap^v) v₁* + D_U v₁* + D_U G^v v₁* - λ_lin(v₁ + G^v v₁)(v₁* + G^v v₁*) = -Ê_v` (4.48).

## Motivation

The correction `v₁` of Proposition 2 is found from forms on the balls `B(0, ρ)`. Which forms
are they, in terms of the fields of Section 4.4, and do the estimates (4.49) to (4.58) give the
hypotheses of the fixed-point theorem?

## The idea

Only the principal part `⟨L^U f, g⟩` of the form, with the drift `-½ ξ·∇`, needs the ball: it is
the similarity form of the ball at the background `Ū`. Every other term is a bounded form on
`H¹(ℝ³)³` evaluated at zero extensions:

* `⟨D_U (f + G^v f), g⟩ = b(U, f + G^v f, g) + b(f + G^v f, U, g) - λ_con ⟨f + G^v f, g⟩`, with
  `b` the convection form and `U` the perturbation of Proposition 1;
* `-λ̄ ⟨f, g⟩` and `-⟨L_ap^v f, g⟩ = ∑ⱼ ⟨qⱼ, f⟩ ⟨Q ψ̄ⱼ + rⱼ, g⟩` (the projections `P_v Π` drop out
  against a divergence-free `g` orthogonal to `v̄`);
* the coupling `⟨f + G^v f, g⟩` of the feedback term, the load
  `-⟨Ê_v, g⟩ = -⟨E_v, g⟩ - b(U, v̄, g) - b(v̄, U, g)`, and the functional
  `λ_lin((I + G^v) f) = ⟨h₀, (I + G^v) f⟩ + b((I + G^v) f, U, v̄) - b(U, v̄, (I + G^v) f)` of
  (4.49).

With these forms, (4.55) is `quadratic_le_form_fields` at the zero extension, and a smooth compactly
supported test field of the class is represented on every large ball by its test velocity.

## Main results

* `Fields`: the fields of Section 4.4. `Fields.G`, `Fields.lamLin`, `Fields.perturbation`,
  `Fields.coupling`, `Fields.forcing`: the map `G^v`, the functional `λ_lin((I + G^v) ·)` and
  the whole-space forms. `Fields.ballForm`, `Fields.ballCoupling`, `Fields.ballLoad`: the forms
  of (4.48) on a ball.
* `TestField`: the smooth compactly supported divergence-free fields of the odd class
  orthogonal to `v̄`.
* `Fields.exists_correction` (all fields with the stated bounds): the correction `v₁` of
  Proposition 2, in the odd class, divergence-free, orthogonal to `v̄`, with the bound of
  Assumption 7 and the equation (4.48) tested with every `TestField`.

## Readings

* The lower bound of `⟨(L₀ - L_ap^v) f, f⟩` by Lemma 3 is the hypothesis `h423`, stated without
  the term `-λ̄ ‖f‖²`, which is added in the proof.
* (4.53) (`h453`), the continuity of `λ_lin (I + G^v)` in `L²` (`hℓ2`) and (4.58) (`h458`) are
  hypotheses; `Coercivity.lean` proves their ingredients (4.51), (4.52) and the first terms of
  (4.58).
* The inclusion `H¹₀(B) → L⁴(B)` is the one of PDEAtlas (`h10L4Inclusion`).
* (4.54) enters with the constant `K₄ = 2 / (3^{3/4} π)` of Lemma 6, which is the `K₄` of the
  coefficients (4.56) here.

## Relations

`Fields.exists_correction` is `Eigenpair.exists_correction` with the forms above. The principal
part tested with a test velocity is `similarityPrincipalForm_ballTestField`, and the zero
extension of a test velocity is `zeroExtendBall_ballTestField`.

## What stays open

The hypotheses `h423`, `h453`, `h458` for given fields. The passage from the tested equation
to (1.18) against all divergence-free test fields (the symmetry extension and the direction
of `v̄`) is in `Eigenpair/Conclusion.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace NavierStokes.Symmetry
open SobolevSpace.Inequalities
open scoped ENNReal RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Topology

namespace NavierStokes.Nonuniqueness.Exact.Eigenpair

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 univ)
local notation "Vb" ρ => IncompressibleFlow.SolenoidalSpace
  (ZeroBoundaryVectorSpace.divergence (n := 3) (Ω := Metric.ball (0 : ℝ^3) ρ))

-- The cached norms of `SimilarityTransport`, so that the forms on the ball have one type.
attribute [local instance] innerProductSpaceSolenoidal normedSpaceSolenoidal
  completeSpaceSolenoidal normedAddCommGroupSolenoidal seminormedAddCommGroupSolenoidal
  normedAddCommGroupSolenoidalDual seminormedAddCommGroupSolenoidalDual

/-- **The fields of Section 4.4**: the background `Ū` on every ball, the perturbation `U` of
Proposition 1, the approximate eigenpair `(λ̄, v̄)`, the finite-rank data `qⱼ = λ̄ⱼ⁻¹ Q ψ̄ⱼ 1_Ω`,
`φ̄ⱼ^v` and `Q ψ̄ⱼ + rⱼ^v` of (4.45) and (4.46), the field `h₀` of (4.49) and the residual `E_v`. -/
structure Fields (F : Type*) [Fintype F] (Ubar : ℝ^3 → ℝ^3) (ρ₀ : ℝ) where
  /-- The restriction of `Ū` to the ball, in `W^{1,∞}`. -/
  background : ∀ ρ : ℝ, Fin 3 → W^{1,∞}(Metric.ball (0 : ℝ^3) ρ)
  /-- The restriction represents `Ū`. -/
  background_ae : ∀ ρ, ρ₀ ≤ ρ → ∀ i,
    (((background ρ i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ))
      (baseIndex 3 1) : DerivLp 3 ∞ (Metric.ball (0 : ℝ^3) ρ)) : ℝ^3 → ℝ) =ᵐ[domainMeasure 3
        (Metric.ball (0 : ℝ^3) ρ)] fun x ↦ Ubar x i
  /-- `div Ū = 0` on the ball. -/
  background_div : ∀ ρ, ρ₀ ≤ ρ →
    ∑ i, (background ρ i : WkpAmbientOn 3 1 ∞ (Metric.ball (0 : ℝ^3) ρ))
      (singleDerivIndex 3 i) = 0
  /-- The perturbation `U` of Proposition 1. -/
  U : H
  /-- `div U = 0`. -/
  U_div : Stationary.divergenceCLM U = 0
  /-- The approximate eigenfunction `v̄`. -/
  vbar : H
  /-- The approximate eigenvalue `λ̄`. -/
  lambdabar : ℝ
  /-- The fields `qⱼ = (λ̄ⱼ^v)⁻¹ Q ψ̄ⱼ^v`, extended by zero from `Ω`. -/
  q : F → M
  /-- The fields `φ̄ⱼ^v` of (4.46). -/
  Φ : F → H
  /-- The fields `φ̄ⱼ^v` are divergence-free. -/
  Φ_div : ∀ j, Stationary.divergenceCLM (Φ j) = 0
  /-- The right sides `Q ψ̄ⱼ^v + rⱼ^v` of the equations of the `φ̄ⱼ^v`. -/
  f : F → M
  /-- The field `h₀ = ½ x·∇v̄ - Δv̄ - (Ū·∇)v̄ + (∇Ū)ᵀ v̄` of (4.49). -/
  h0 : M
  /-- The residual `E_v` of the approximate eigenpair. -/
  Ev : M

/-- **The test fields of the truncated class**: smooth compactly supported divergence-free
fields in the odd class that are orthogonal to `v̄` in `L²`. -/
structure TestField (vbar : H) where
  /-- The field. -/
  φ : ℝ^3 → ℝ^3
  /-- It is smooth, compactly supported and divergence-free. -/
  solenoidal : IsSolenoidalTestField φ
  /-- It is in the odd axisymmetric class. -/
  odd : IsOddAxisymmetric φ
  /-- It is orthogonal to `v̄`. -/
  orthogonal : ⟪Stationary.massCLM (Stationary.testFieldH1 φ solenoidal.1 solenoidal.2.1),
    Stationary.massCLM vbar⟫ = 0

/-- The `H¹(ℝ³)³` class of a test field. -/
abbrev TestField.toH1 {vbar : H} (t : TestField vbar) : H :=
  Stationary.testFieldH1 t.φ t.solenoidal.1 t.solenoidal.2.1

/-- The zero extension from the divergence-free zero-boundary fields of a ball. -/
def extend (ρ : ℝ) : (Vb ρ) →L[ℝ] H :=
  (zeroExtendBall ρ).comp (ZeroBoundaryVectorSpace.divergence (n := 3)
    (Ω := Metric.ball (0 : ℝ^3) ρ)).ker.subtypeL

/-- `extend` is the zero extension of the underlying field. -/
theorem extend_apply (ρ : ℝ) (u : Vb ρ) :
    extend ρ u = zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) :=
  rfl

namespace Fields

variable {F : Type*} [Fintype F] {Ubar : ℝ^3 → ℝ^3} {ρ₀ : ℝ}

/-- **The map `G^v`** of (4.46): `G^v v₁ = ∑ⱼ (λ̄ⱼ^v)⁻¹ ⟨v₁, Q ψ̄ⱼ^v⟩_Ω φ̄ⱼ^v`. -/
def G (D : Fields F Ubar ρ₀) : H →L[ℝ] H := finiteRankCorrection D.q D.Φ

/-- **The functional `λ_lin((I + G^v) ·)`** of (4.49):
`w ↦ ⟨h₀ - (U·∇)v̄ + (∇U)ᵀ v̄, (I + G^v) w⟩`. -/
def lamLin (D : Fields F Ubar ρ₀) : StrongDual ℝ H :=
  ((innerSL ℝ D.h0).comp Stationary.massCLM + lamLinU D.U D.vbar).comp
    (ContinuousLinearMap.id ℝ H + D.G)

/-- Evaluation of `lamLin`. -/
theorem lamLin_apply (D : Fields F Ubar ρ₀) (w : H) :
    D.lamLin w = ⟪D.h0, Stationary.massCLM (w + D.G w)⟫ + lamLinU D.U D.vbar (w + D.G w) :=
  rfl

/-- **The whole-space part of the form of (4.48)**:
`(f, g) ↦ ⟨D_U (f + G^v f), g⟩ - λ̄ ⟨f, g⟩ - ⟨L_ap^v f, g⟩`. -/
def perturbation (D : Fields F Ubar ρ₀) : H →L[ℝ] H →L[ℝ] ℝ :=
  (Stationary.convectionTrilinear D.U + Stationary.convectionTrilinear.flip D.U -
      lamCon D.U D.vbar • Selfsimilar.massForm).comp (ContinuousLinearMap.id ℝ H + D.G) -
    D.lambdabar • Selfsimilar.massForm +
    ∑ j, ((innerSL ℝ (D.q j)).comp Stationary.massCLM).smulRight
      ((innerSL ℝ (D.f j)).comp Stationary.massCLM)

/-- Evaluation of `perturbation`. -/
theorem perturbation_apply (D : Fields F Ubar ρ₀) (w z : H) :
    D.perturbation w z =
      Stationary.convectionTrilinear D.U (w + D.G w) z +
        Stationary.convectionTrilinear (w + D.G w) D.U z -
        lamCon D.U D.vbar * ⟪Stationary.massCLM (w + D.G w), Stationary.massCLM z⟫ -
        D.lambdabar * ⟪Stationary.massCLM w, Stationary.massCLM z⟫ +
        ∑ j, ⟪D.q j, Stationary.massCLM w⟫ * ⟪D.f j, Stationary.massCLM z⟫ := by
  simp only [perturbation, Selfsimilar.massForm, add_apply, sub_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, smul_eq_mul]

/-- **The coupling of the feedback term**: `(f, g) ↦ ⟨f + G^v f, g⟩`. -/
def coupling (D : Fields F Ubar ρ₀) : H →L[ℝ] H →L[ℝ] ℝ :=
  Selfsimilar.massForm.comp (ContinuousLinearMap.id ℝ H + D.G)

/-- Evaluation of `coupling`. -/
theorem coupling_apply (D : Fields F Ubar ρ₀) (w z : H) :
    D.coupling w z = ⟪Stationary.massCLM (w + D.G w), Stationary.massCLM z⟫ :=
  rfl

/-- **The load `g ↦ -⟨Ê_v, g⟩`** of (4.48), with `Ê_v = E_v + (U·∇)v̄ + (v̄·∇)U` tested with
divergence-free fields orthogonal to `v̄`. -/
def forcing (D : Fields F Ubar ρ₀) : StrongDual ℝ H :=
  -((innerSL ℝ D.Ev).comp Stationary.massCLM) - Stationary.convectionTrilinear D.U D.vbar -
    Stationary.convectionTrilinear D.vbar D.U

/-- Evaluation of `forcing`. -/
theorem forcing_apply (D : Fields F Ubar ρ₀) (z : H) :
    D.forcing z = -⟪D.Ev, Stationary.massCLM z⟫ - Stationary.convectionTrilinear D.U D.vbar z -
      Stationary.convectionTrilinear D.vbar D.U z :=
  rfl

/-- **The form of (4.48) on a ball**, without the feedback term: the similarity form of the
ball at the background `Ū`, plus the whole-space part at the zero extensions. -/
def ballForm (D : Fields F Ubar ρ₀) (ρ : ℝ) : (Vb ρ) →L[ℝ] StrongDual ℝ (Vb ρ) :=
  solenoidalSimilarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball (D.background ρ) 0 +
    D.perturbation.bilinearComp (extend ρ) (extend ρ)

/-- Evaluation of `ballForm`. -/
theorem ballForm_apply (D : Fields F Ubar ρ₀) (ρ : ℝ) (u v : Vb ρ) :
    D.ballForm ρ u v =
      similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball (D.background ρ) 0
          (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
        D.perturbation (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))
          (zeroExtendBall ρ (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) := by
  simp only [ballForm, solenoidalSimilarityPrincipalForm, add_apply,
    PDE.Analysis.Evolution.restrictForm_apply, ContinuousLinearMap.bilinearComp_apply,
    extend_apply]

/-- The coupling of the feedback term on a ball. -/
def ballCoupling (D : Fields F Ubar ρ₀) (ρ : ℝ) : (Vb ρ) →L[ℝ] StrongDual ℝ (Vb ρ) :=
  D.coupling.bilinearComp (extend ρ) (extend ρ)

/-- Evaluation of `ballCoupling`. -/
theorem ballCoupling_apply (D : Fields F Ubar ρ₀) (ρ : ℝ) (u v : Vb ρ) :
    D.ballCoupling ρ u v =
      D.coupling (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))
        (zeroExtendBall ρ (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) :=
  rfl

/-- The load on a ball. -/
def ballLoad (D : Fields F Ubar ρ₀) (ρ : ℝ) : StrongDual ℝ (Vb ρ) :=
  D.forcing.comp (extend ρ)

/-- Evaluation of `ballLoad`. -/
theorem ballLoad_apply (D : Fields F Ubar ρ₀) (ρ : ℝ) (v : Vb ρ) :
    D.ballLoad ρ v = D.forcing (zeroExtendBall ρ (v : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) :=
  rfl

/-- **The tested form of a test field**: the functional
`w ↦ ⟨w, (L^U)* φ⟩ + ⟨D_U (w + G^v w), φ⟩ - λ̄ ⟨w, φ⟩ - ⟨L_ap^v w, φ⟩` on `H¹(ℝ³)³`, where
`(L^U)* φ = profileAdjoint Ū φ` is the adjoint of the linearization at `Ū` applied to `φ`. -/
def testedForm (D : Fields F Ubar ρ₀) (hUbarm : AEStronglyMeasurable Ubar volume)
    (hUbar2 : LocallyIntegrable (fun x ↦ ‖Ubar x‖ ^ 2) volume) (t : TestField D.vbar) :
    StrongDual ℝ H :=
  (innerSL ℝ (profileAdjointCoordinates hUbarm hUbar2 t.solenoidal.1
    t.solenoidal.2.1)).comp Stationary.massCLM + D.perturbation.flip t.toH1

/-- Evaluation of `testedForm`. -/
theorem testedForm_apply (D : Fields F Ubar ρ₀) (hUbarm : AEStronglyMeasurable Ubar volume)
    (hUbar2 : LocallyIntegrable (fun x ↦ ‖Ubar x‖ ^ 2) volume) (t : TestField D.vbar) (w : H) :
    D.testedForm hUbarm hUbar2 t w =
      (∫ x, ⟪Stationary.representative w x, profileAdjoint Ubar t.φ x⟫) +
        D.perturbation w t.toH1 := by
  rw [← inner_massCLM_profileAdjointCoordinates hUbarm hUbar2 t.solenoidal.1 t.solenoidal.2.1,
    real_inner_comm]
  rfl

/-- **(4.55) on a ball, without the feedback term.** For a divergence-free zero-boundary
field `u` of the ball with the lower bound of `⟨(L₀ - L_ap^v) u, u⟩ + λ̄ ‖u‖²` by Lemma 3
(`h423`), and with the coefficients (4.56),

`a ‖u‖₂² + b ‖∇u‖₂² - c ‖u‖₂ ‖∇u‖₂ ≤ ⟨(L₀ - L_ap^v) u + D_U u + D_U G^v u, u⟩`.

This is `quadratic_le_form_fields` at the zero extension of `u`. -/
theorem ballForm_lower_bound (D : Fields F Ubar ρ₀)
    {η₁ M₁ M₂ g Θs lcon Θφ Θdφ a b c : ℝ}
    (hco : Coefficients sobolevProductConstantThree η₁ D.lambdabar M₁ M₂ g Θs lcon Θφ Θdφ a b c)
    (hΘφ : 0 ≤ Θφ) (hΘdφ : 0 ≤ Θdφ) (hg : ‖Stationary.gradientCLM D.U‖ ≤ g)
    (hlcon : |lamCon D.U D.vbar| ≤ lcon)
    (h421 : ∀ w : H, ‖Stationary.massCLM (D.G w)‖ ≤ Θφ * ‖Stationary.massCLM w‖)
    (h421' : ∀ w : H, ‖Stationary.gradientCLM (D.G w)‖ ≤ Θdφ * ‖Stationary.massCLM w‖)
    (hΘs : ∀ w : H, |⟪Stationary.massCLM (w + D.G w), Stationary.massCLM w⟫| ≤
      Θs * ‖Stationary.massCLM w‖ ^ 2)
    {ρ : ℝ} (u : Vb ρ)
    (h423 : (1 / 4 - η₁ - M₂) *
          ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        (1 - M₁) *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
        similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball (D.background ρ) 0
            (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
          ∑ j, ⟪D.q j, Stationary.massCLM
              (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))⟫ *
            ⟪D.f j, Stationary.massCLM
              (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))⟫) :
    a * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
      b * ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 -
      c * ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ *
        ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ≤
          D.ballForm ρ u u := by
  have hx := norm_massCLM_zeroExtendBall (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))
  have hy := norm_gradientCLM_zeroExtendBall (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))
  have h := quadratic_le_form_fields (vbar := D.vbar) D.G D.U_div (divergenceCLM_zeroExtendBall u.2)
    (divergenceCLM_finiteRankCorrection D.Φ_div _) hco hΘφ hΘdφ hg hlcon (h421 _) (h421' _)
    (hΘs _) (T₁ := similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball
        (D.background ρ) 0 (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))
        (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
      ∑ j, ⟪D.q j, Stationary.massCLM
          (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))⟫ *
        ⟪D.f j, Stationary.massCLM
          (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))⟫ -
      D.lambdabar * ‖Stationary.massCLM
        (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))‖ ^ 2) (by
      rw [hx, hy]
      linarith [h423])
  rw [hx, hy] at h
  -- The identities are composed by hand: rewriting would compare forms of the ball with
  -- forms of the whole space.
  have hB := (ballForm_apply D ρ u u).trans
    (congrArg (HAdd.hAdd _) (perturbation_apply D _ _))
  refine h.trans (le_of_eq (Eq.trans ?_ hB.symm))
  simp only [map_add, add_apply, real_inner_self_eq_norm_sq, hx]
  ring

/-- **A test field is represented on every large ball.** For a test field `t` of the class and
every ball that contains its support, the test velocity `g` of `t` lies in the truncated
space, and the forms of the ball tested with `g` are the whole-space functionals of `t` at
the zero extension: `B(u, g) = testedForm t (u)`, `C(u, g) = ⟨u + G^v u, φ⟩` and
`ell(g) = -⟨Ê_v, φ⟩`. -/
theorem exists_ballTest (D : Fields F Ubar ρ₀) (hUbarm : AEStronglyMeasurable Ubar volume)
    (hUbar2 : LocallyIntegrable (fun x ↦ ‖Ubar x‖ ^ 2) volume) (t : TestField D.vbar) :
    ∃ ρ₁, ∀ ρ, ρ₁ ≤ ρ → ρ₀ ≤ ρ →
      ∃ g ∈ truncatedSpace D.vbar ρ, D.ballLoad ρ g = D.forcing t.toH1 ∧
        ∀ u ∈ truncatedSpace D.vbar ρ,
          D.ballForm ρ u g = D.testedForm hUbarm hUbar2 t
            (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) ∧
          D.ballCoupling ρ u g = D.coupling.flip t.toH1
            (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))) := by
  obtain ⟨ρ₁, hρ₁⟩ := t.solenoidal.2.1.isCompact.isBounded.subset_ball (0 : ℝ^3)
  refine ⟨ρ₁, fun ρ hρ1 hρ0 ↦ ?_⟩
  have hsupp : tsupport t.φ ⊆ Metric.ball 0 ρ := hρ₁.trans (Metric.ball_subset_ball hρ1)
  have hext : zeroExtendBall ρ (ballTestField t.solenoidal hsupp) = t.toH1 :=
    zeroExtendBall_ballTestField t.solenoidal hsupp
  refine ⟨ballTest t.solenoidal hsupp, mem_truncatedSpace.mpr
    ⟨ballTest_mem_oddSector t.solenoidal hsupp t.odd, ?_⟩, ?_, fun u _ ↦ ⟨?_, ?_⟩⟩
  · change ⟪Stationary.massCLM D.vbar,
      Stationary.massCLM (zeroExtendBall ρ (ballTestField t.solenoidal hsupp))⟫ = 0
    rw [hext, real_inner_comm]
    exact t.orthogonal
  · change D.forcing (zeroExtendBall ρ (ballTestField t.solenoidal hsupp)) = _
    rw [hext]
  · have hB : D.ballForm ρ u (ballTest t.solenoidal hsupp) =
        similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball (D.background ρ) 0
          (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (ballTestField t.solenoidal hsupp) +
        D.perturbation (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))
          (zeroExtendBall ρ (ballTestField t.solenoidal hsupp)) :=
      ballForm_apply D ρ u (ballTest t.solenoidal hsupp)
    have hP := similarityPrincipalForm_ballTestField (D.background ρ) (D.background_ae ρ hρ0)
      (D.background_div ρ hρ0) u.2 t.solenoidal hsupp
    rw [hext] at hB
    exact hB.trans ((congrArg (· + _) hP).trans (testedForm_apply D hUbarm hUbar2 t _).symm)
  · change D.coupling (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))
      (zeroExtendBall ρ (ballTestField t.solenoidal hsupp)) = _
    rw [hext, ContinuousLinearMap.flip_apply]

/-- **The correction `v₁` of Proposition 2 from the fields of Section 4.4.** Let the
coefficients `a`, `b`, `c` be chosen as in (4.56) and let Assumption 7 hold. Assume the lower
bound of `⟨(L₀ - L_ap^v) f, f⟩` by Lemma 3 (`h423`), `‖∇U‖₂ ≤ g`, `|λ_con| ≤ lcon`, the bounds
(4.21) of `G^v`, the bound `Θ_s` of `⟨f + G^v f, f⟩`, (4.53) on the constrained class, the
continuity of `λ_lin (I + G^v)` in `L²`, and (4.58). Then there is `v₁ ∈ H¹(ℝ³)³` in the odd
class, divergence-free and orthogonal to `v̄`, with

`‖v₁‖²_{H¹,η} ≤ ε̂² / (4 (ã - η b) (b - c / (2 √η))) < R²`,

that satisfies (4.48) tested with every `TestField`:

`⟨v₁, (L^U)* φ⟩ + ⟨D_U v, φ⟩ - λ̄ ⟨v₁, φ⟩ - ⟨L_ap^v v₁, φ⟩ - λ_lin(v) ⟨v, φ⟩ = -⟨Ê_v, φ⟩`,
`v = v₁ + G^v v₁`. -/
theorem exists_correction (D : Fields F Ubar ρ₀) (hUbarm : AEStronglyMeasurable Ubar volume)
    (hUbar2 : LocallyIntegrable (fun x ↦ ‖Ubar x‖ ^ 2) volume)
    {η R a b c Θs M₅ ε₅ εhat η₁ M₁ M₂ g lcon Θφ Θdφ Cℓ : ℝ}
    (h7 : EigenpairBoundedMapping η R a b c Θs M₅ ε₅ εhat) (hc : 0 ≤ c) (hM₅ : 0 ≤ M₅)
    (hε₅ : 0 ≤ ε₅)
    (hco : Coefficients sobolevProductConstantThree η₁ D.lambdabar M₁ M₂ g Θs lcon Θφ Θdφ a b c)
    (hΘφ : 0 ≤ Θφ) (hΘdφ : 0 ≤ Θdφ) (hg : ‖Stationary.gradientCLM D.U‖ ≤ g)
    (hlcon : |lamCon D.U D.vbar| ≤ lcon)
    (h421 : ∀ w : H, ‖Stationary.massCLM (D.G w)‖ ≤ Θφ * ‖Stationary.massCLM w‖)
    (h421' : ∀ w : H, ‖Stationary.gradientCLM (D.G w)‖ ≤ Θdφ * ‖Stationary.massCLM w‖)
    (hΘs : ∀ w : H, |⟪Stationary.massCLM (w + D.G w), Stationary.massCLM w⟫| ≤
      Θs * ‖Stationary.massCLM w‖ ^ 2)
    (h423 : ∀ ρ, ρ₀ ≤ ρ → ∀ u ∈ truncatedSpace D.vbar ρ,
      (1 / 4 - η₁ - M₂) *
          ‖ZeroBoundaryVectorSpace.toLp (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 +
        (1 - M₁) *
          ‖ZeroBoundaryVectorSpace.gradient (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3))‖ ^ 2 ≤
        similarityPrincipalForm Metric.isOpen_ball Metric.isBounded_ball (D.background ρ) 0
            (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)) +
          ∑ j, ⟪D.q j, Stationary.massCLM
              (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))⟫ *
            ⟪D.f j, Stationary.massCLM
              (zeroExtendBall ρ (u : H¹₀(Metric.ball (0 : ℝ^3) ρ; ℝ^3)))⟫)
    (h453 : ∀ w ∈ oddSectorH1, Stationary.divergenceCLM w = 0 →
      ⟪Stationary.massCLM w, Stationary.massCLM D.vbar⟫ = 0 → |D.lamLin w| ≤ (M₅ + ε₅ / √η) *
        √(η * ‖Stationary.massCLM w‖ ^ 2 + ‖Stationary.gradientCLM w‖ ^ 2))
    (hCℓ : 0 ≤ Cℓ) (hℓ2 : ∀ w : H, |D.lamLin w| ≤ Cℓ * ‖Stationary.massCLM w‖)
    (h458 : ∀ z : H, |D.forcing z| ≤ εhat * ‖Stationary.massCLM z‖) :
    ∃ v₁ : H, v₁ ∈ oddSectorH1 ∧ Stationary.divergenceCLM v₁ = 0 ∧
      ⟪Stationary.massCLM v₁, Stationary.massCLM D.vbar⟫ = 0 ∧
      η * ‖Stationary.massCLM v₁‖ ^ 2 + ‖Stationary.gradientCLM v₁‖ ^ 2 ≤ R ^ 2 ∧
      η * ‖Stationary.massCLM v₁‖ ^ 2 + ‖Stationary.gradientCLM v₁‖ ^ 2 ≤
        εhat ^ 2 / (4 * (aTilde a Θs M₅ ε₅ η R - η * b) * (b - c / (2 * √η))) ∧
      ∀ t : TestField D.vbar,
        (∫ x, ⟪Stationary.representative v₁ x, profileAdjoint Ubar t.φ x⟫) +
            D.perturbation v₁ t.toH1 - D.lamLin v₁ * D.coupling v₁ t.toH1 =
          D.forcing t.toH1 := by
  obtain ⟨v₁, hodd, hdiv, horth, hR, hN, heq⟩ := Eigenpair.exists_correction D.vbar ρ₀
    (fun ρ ↦ h10L4Inclusion (by norm_num) (by norm_num) Metric.isOpen_ball Metric.isBounded_ball)
    (fun ρ _ ↦ h10L4Inclusion_injective (by norm_num) (by norm_num) Metric.isOpen_ball
      Metric.isBounded_ball)
    (fun ρ _ ↦ h10L4Inclusion_isCompactOperator (by norm_num) (by norm_num) Metric.isOpen_ball
      Metric.isBounded_ball)
    D.ballForm D.ballCoupling D.ballLoad D.lamLin
    (fun ρ u ↦ h10L4Inclusion_ae (by norm_num) (by norm_num) Metric.isOpen_ball
      Metric.isBounded_ball u)
    h7 hc hM₅ hε₅ hCℓ
    (fun ρ hρ u hu ↦ ballForm_lower_bound D hco hΘφ hΘdφ hg hlcon h421 h421' hΘs u
      (h423 ρ hρ u hu))
    (fun ρ _ u _ ↦ by
      rw [ballCoupling_apply, coupling_apply, ← norm_massCLM_zeroExtendBall]
      exact hΘs _)
    h453
    (fun ρ _ u _ ↦ by
      rw [← norm_massCLM_zeroExtendBall]
      exact hℓ2 _)
    (fun ρ _ v _ ↦ by
      rw [ballLoad_apply, ← norm_massCLM_zeroExtendBall]
      exact h458 _)
    (D.testedForm hUbarm hUbar2) (fun t ↦ D.coupling.flip t.toH1) (fun t ↦ D.forcing t.toH1)
    (D.exists_ballTest hUbarm hUbar2)
  refine ⟨v₁, hodd, hdiv, horth, hR, hN, fun t ↦ ?_⟩
  have h := heq t
  rw [testedForm_apply, ContinuousLinearMap.flip_apply] at h
  exact h

end Fields

end NavierStokes.Nonuniqueness.Exact.Eigenpair
