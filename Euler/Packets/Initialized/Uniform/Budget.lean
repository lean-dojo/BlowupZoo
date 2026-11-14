/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Initialized.Uniform.ParameterBounds
public import Euler.Packets.Profile.Envelope
public import Euler.Packets.Initialized.Profiles.Basic
public import Euler.Packets.Source.Coefficients.Budget

/-!
# The canonical all-order correction

A packet branch at its canonical radius supplies the source budgets of the correction together
with scalar bounds by one parameter `W`; `UniformSourceBudget` packages them, and both the
zero-history and the positive-history branches provide one. Its all-order budget
`UniformSourceBudget.budget` is the drift correction budget at frequency `k`, whose only frequency
guard is the polynomial condition `uniformConstant W^uniformPower ≤ smallPower k` together with the
margins `4 ≤ k`, `64 ≤ expansion k` and `1 ≤ log k`. `initializedUniformSource` is the uniform
source budget of the initialized branch.

## Main definitions

* `Euler.PacketTerminalDatum.UniformSourceBudget`: the source budgets at a common radius with
  their bounds by `W`.
* `Euler.PacketTerminalDatum.UniformSourceBudget.budget`: its all-order correction budget.
* `Euler.PacketTerminalDatum.initializedCanonicalBudget`,
  `Euler.PacketTerminalDatum.initializedUniformSource`: the budgets of the initialized branch at
  the common radius, as packet budgets and as a uniform source budget.

## Main results

* `Euler.PacketTerminalDatum.UniformSourceBudget.five_costs_bound`: the five correction costs are
  at most `uniformConstant * W ^ uniformPower`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketCylinderField
  Euler.PacketTimeProfile Euler.PacketCorrectionConstants Euler.PacketCorrectionScalar
  Euler.PacketSourceFrequency Euler.PacketCorrectionCoefficients Euler.PacketInitializedCost
  Euler.PacketCoarseMajorant Euler.PacketCorrectionPrimitive Euler.ParameterWordGevrey
open scoped ContDiff

section Uniform

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} (hTime : M.T = D.T) (S : Solver period D) (A : Solution period D 0)
  (α : ℝ) (hα : 0 < α) (W : ℝ)

/-- The source budgets of a packet branch at one common radius `R`, for the solver `S` and the
primary `A` with amplitude `α`, together with the scalar bounds by `W` that the uniform frequency
comparison uses. The zero-history and the positive-history branches both provide one at their
canonical radius, so the uniform correction and its bounds are proved once. -/
structure UniformSourceBudget where
  /-- The time profile of the solver budget. -/
  g : C(Icc (0 : ℝ) D.T, ℝ)
  /-- The solver growth profile is positive at every time in [0,T]. -/
  g_pos : ∀ t, 0 < g t
  /-- The common radius. -/
  R : ℝ
  /-- The common radius R is at least one. -/
  one_le_radius : 1 ≤ R
  /-- The solver has the grade budget at the common radius. -/
  grade : S.GradeBudget g g_pos R
  /-- The mean budget at the common radius. -/
  mean : Euler.MeanPacketProvider.Budget M 6 R
  /-- The mean velocity, time-derivative and pressure-gradient grade costs fit R. -/
  mean_guards : mean.GradeGuards
  /-- The budget of the source coefficients. -/
  coefficients : CoefficientBudget (sourceCoefficientData M S hTime)
  /-- The Fin 4 Sobolev source-coefficient radius fits the common radius R. -/
  coefficientRadius_le : sobolevCoefficientRadius (Fin 4) coefficients.Rc ≤ R
  /-- The source coefficient term cost fits the common radius R. -/
  termCost_le : coefficients.termCost ≤ R
  /-- The grade one budget of the primary at the grade scales of `α g`. -/
  primary : ProfileBudget ((ProfileRegularity.primary A (sourceOperators M S) rfl).changeTime
    hTime.symm M.T_pos.le) (Scales.ofTimeProfile g g_pos hTime.symm α hα) R 1
  /-- The normal budget at the common radius. -/
  normal : Euler.TransversePacketJoin.NormalBudget D 6 R
  /-- The frame constants of the source. -/
  frame : SourceBudget D
  /-- The coefficients of the correction equation. -/
  correction : CorrectionCoefficientBudget D period
  /-- The scalar bounds by `W` and by its envelope. -/
  one_le_bound : 1 ≤ W
  /-- The transverse packet lifespan T is at most one. -/
  total_time : D.T ≤ 1
  /-- The scaled growth profile αg is at most W at every time. -/
  profile_le : ∀ t, α * g t ≤ W
  /-- The common radius is at most the polynomial envelope of W. -/
  radius_le : R ≤ envelope W
  /-- The source coefficient term cost is at most W. -/
  termCost_le_bound : coefficients.termCost ≤ W
  /-- The inverse-frame, metric, pressure and linear/quadratic correction primitives are bounded
  by envelope W. -/
  correction_le : CorrectionBounds D period correction (envelope W)
  /-- The frame coefficient derivative radius is at most W. -/
  frameRadius_le : frame.Rc ≤ W
  /-- The frame coefficient amplitude is at most W. -/
  frameAmplitude_le : frame.C₀ ≤ W
  /-- The normal coefficient derivative radius is at most W. -/
  normalRadius_le : normal.Rc ≤ W
  /-- The normal inverse-frame/strain amplitude is at most W. -/
  normalAmplitude_le : normal.C ≤ W
  /-- The normal denominator inverse radius is at most W. -/
  normalInverse_le : normal.Ri ≤ W

namespace UniformSourceBudget

variable {M hTime S A α hα W} (B : UniformSourceBudget M hTime S A α hα W)

/-- The grade scales of the source profile `α g`. -/
abbrev scales : Scales (Icc (0 : ℝ) M.T) := Scales.ofTimeProfile B.g B.g_pos hTime.symm α hα

/-- The growth of the grade scales is `α g`. -/
theorem scales_growth : timeProfileChange B.scales.growth hTime = α • B.g :=
  Scales.ofTimeProfile_growth B.g B.g_pos hTime.symm α hα

/-- The grade scale is at most `W`. -/
private theorem scales_H0_le : B.scales.H0 ≤ W :=
  Scales.ofTimeProfile_H0_le B.g B.g_pos hTime.symm α hα W B.one_le_bound B.profile_le

/-- The radius, the grade scale, the multiplier cost and the correction coefficients are bounded
by the envelope. -/
theorem parameters : 1 ≤ envelope W ∧ B.R ≤ envelope W ∧ B.scales.H0 ≤ envelope W ∧
    B.coefficients.multiplierCost ≤ envelope W ∧
    CorrectionBounds D period B.correction (envelope W) := by
  obtain ⟨h1, hW, -, -⟩ := envelope_bounds W (zero_le_one.trans B.one_le_bound)
  have ht := B.coefficients.twice_multiplierCost_le
  have hn := B.coefficients.multiplierCost_nonneg
  have hc : B.coefficients.multiplierCost ≤ W := by linarith only [ht, hn, B.termCost_le_bound]
  exact ⟨h1, B.radius_le, B.scales_H0_le.trans hW, hc.trans hW, B.correction_le⟩

/-- The five correction costs are at most `uniformConstant * W ^ uniformPower`. -/
theorem five_costs_bound :
    tailPolynomialConstant B.R B.scales.H0 B.coefficients.termCost ≤
      uniformConstant*W^uniformPower ∧
    B.coefficients.multiplierCost ≤ uniformConstant*W^uniformPower ∧
    12*growth D period B.correction B.R B.scales.H0 B.coefficients.multiplierCost*D.T ≤
      uniformConstant*W^uniformPower ∧
    8*growth D period B.correction B.R B.scales.H0 B.coefficients.multiplierCost*D.T*
        drift B.R B.scales.H0 B.coefficients.multiplierCost/
      initialRadius B.R B.correction.M B.correction.Rc ≤ uniformConstant*W^uniformPower ∧
    8*growth D period B.correction B.R B.scales.H0 B.coefficients.multiplierCost*D.T/
      initialRadius B.R B.correction.M B.correction.Rc ≤ uniformConstant*W^uniformPower := by
  obtain ⟨he, hr, hh, hc, hK⟩ := B.parameters
  have hEW := (envelope_bounds W (zero_le_one.trans B.one_le_bound)).2.1
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := Euler.PacketFiveCost.five_costs_bound period D B.correction B.R
    B.scales.H0 B.coefficients.multiplierCost B.coefficients.termCost (envelope W) he
    (zero_le_one.trans B.one_le_radius) B.scales.H0_pos.le B.coefficients.multiplierCost_nonneg
    hr hh hc (B.termCost_le_bound.trans hEW) hK.inverse hK.metric hK.first hK.time hK.base
    hK.pressure hK.linear hK.quadratic hK.radius (B.total_time.trans (B.one_le_bound.trans hEW))
  have h := envelope_bound W B.one_le_bound
  exact ⟨h₁.trans h, h₂.trans h, h₃.trans h, h₄.trans h, h₅.trans h⟩

/-- The all-order correction budget of the source packet at frequency `k`. -/
@[expose] def budget (Ag : SourceCoefficientAgreement M D)
    (k : ℝ) (hk : 4 ≤ k) (hX : 64 ≤ expansion k) (hlog : 1 ≤ Real.log k)
    (hfrequency : uniformConstant * W ^ uniformPower ≤ smallPower k)
    (Ξ : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3) (hΞ : ∀ t, ContDiff ℝ ∞ (Ξ t))
    (hF : ∀ t x, fderiv ℝ (Ξ t) x = D.F.field t x)
    (hdet : ∀ t x, (Euler.PacketPiola.operatorMatrix (D.F.field t x)).det = 1) :
    Euler.AllOrderDriftCorrection.Budget period D.T_pos
      (sourceCorrectionData M hTime S A Ag (truncation k) (truncation_bounds k (by linarith)).1
        k hk) :=
  have costs := B.five_costs_bound
  sourceAllOrderBudget M hTime S A B.one_le_radius B.grade B.mean B.mean_guards B.coefficients
    B.coefficientRadius_le B.termCost_le B.scales α hα B.scales_growth B.primary B.correction Ag
    k hk hX hlog (costs.1.trans hfrequency) (costs.2.1.trans hfrequency)
    (costs.2.2.1.trans hfrequency) (costs.2.2.2.1.trans hfrequency)
    (costs.2.2.2.2.trans hfrequency) Ξ hΞ hF hdet

end UniformSourceBudget

end Uniform

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ) (hα : 0 < α)
  (L : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6)
  (NB : Euler.TransversePacketJoin.NormalBudget D 6 L.R)
  {Rm : ℝ} (LM : Euler.MeanPacketProvider.Budget M 6 Rm)
  (W : ℝ)
  (hW : Euler.PacketRadiusPolynomial.RadiusPrimitives LM L NB
    (sourceCoefficientBudget M (Solver.joined (P := period) τ hτ hτT B) hTime NB) δ ξ W)
  (hprofile : ∀ t, α * L.fullProfile t ≤ W)

/-- The initialized packet budgets at the common radius, with the grade scales of `α` times the
full profile. -/
@[expose] def initializedCanonicalBudget : InitializedPacketBudget M hTime τ hτ hτT B δ ξ α :=
  let BC := sourceCoefficientBudget M (Solver.joined (P := period) τ hτ hτT B) hTime NB
  have guards := initializedRadius_guards LM L NB BC δ ξ
  { joined := initializedJoinedBudget LM L NB BC δ ξ
    primary := budget_initializedJoinedBudget LM L NB BC δ ξ
    normal := initializedNormalBudget LM L NB BC δ ξ
    guards := guards.1
    mean := initializedMeanBudget LM L NB BC δ ξ
    mean_guards := guards.2.1
    coefficients := BC
    coefficientRadius_le := guards.2.2.2.2.2
    termCost_le := guards.2.2.2.2.1
    delta_le_one := hδ1
    alpha_pos := hα
    wordRadius_le := guards.2.2.2.1
    primary_guards := guards.2.2.1
    scales := Scales.ofTimeProfile L.fullProfile L.fullProfile_pos hTime.symm α hα
    growth := Scales.ofTimeProfile_growth L.fullProfile L.fullProfile_pos hTime.symm α hα }

/-- The budgets of the initialized branch at the common radius as a uniform source budget. -/
@[expose] def initializedUniformSource :
    UniformSourceBudget M hTime (Solver.joined τ hτ hτT B)
      (initializedPrimary D τ hτ hτT B δ hδ ξ hs α) α hα W :=
  let P := initializedCanonicalBudget M D hTime τ hτ hτT B δ hδ1 ξ α hα L NB LM
  have hE := envelope_bounds W (zero_le_one.trans hW.one)
  { g := L.fullProfile
    g_pos := L.fullProfile_pos
    R := P.joined.R
    one_le_radius := P.joined.radius_bounds.1
    grade := P.joined.gradeBudget P.normal P.guards
    mean := P.mean
    mean_guards := P.mean_guards
    coefficients := P.coefficients
    coefficientRadius_le := P.coefficientRadius_le
    termCost_le := P.termCost_le
    primary := initializedPrimary_budget M D hTime τ hτ hτT B δ hδ ξ hs α P
    normal := P.normal
    frame := L.toSourceBudget
    correction := L.correctionCoefficients NB period
    one_le_bound := hW.one
    total_time := hW.total_time
    profile_le := hprofile
    radius_le := (Euler.PacketRadiusPolynomial.initializedRadius_le_envelope LM L NB _ δ ξ W hδ
      hW).trans hE.2.2.1
    termCost_le_bound := hW.coefficient_cost
    correction_le := (L.correctionCoefficients_primitive_bound NB period W hW.one hW.joined_radius
      hW.normal_radius hW.joined_frame hW.joined_first hW.normal_amplitude).mono D period hE.2.2.2
    frameRadius_le := hW.joined_radius
    frameAmplitude_le := hW.joined_frame
    normalRadius_le := hW.normal_radius
    normalAmplitude_le := hW.normal_amplitude
    normalInverse_le := hW.normal_inverse }

end Euler.PacketTerminalDatum
