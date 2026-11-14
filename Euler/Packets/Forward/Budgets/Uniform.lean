/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Forward.ForcedBounds

public import Euler.Packets.Forward.Budgets.RadiusPolynomial
import Euler.Packets.Initialized.Uniform.ParameterBounds
import Euler.Analysis.Cutoffs.Spatial
public import Euler.Packets.Forward.Initialized.Correction.Data
import Euler.Packets.Source.CorrectionBudget
public import Euler.Packets.Initialized.Uniform.Bounds

/-!
# Uniform budgets of the direct-forward branch

The forward budgets at the canonical radius satisfy the grade guards and the same polynomial
cost envelope as the positive-history branch, so they form a `UniformSourceBudget`. One frequency
comparison then gives the zero-history correction and its uniform bounds.

## Main definitions

* `Euler.PacketTerminalDatum.forwardInitializedRadius`: the canonical radius of the forward branch.
* `Euler.PacketTerminalDatum.forwardInitializedLinearBudget`,
  `Euler.PacketTerminalDatum.forwardInitializedNormalBudget`,
  `Euler.PacketTerminalDatum.forwardInitializedMeanBudget`: the forward, normal and mean budgets
  at that radius.
* `Euler.PacketTerminalDatum.forwardCanonicalBudget`,
  `Euler.PacketTerminalDatum.forwardUniformSource`: the budgets of the forward branch at the
  canonical radius, as packet budgets and as a uniform source budget.

## Main results

* `Euler.PacketTerminalDatum.forwardInitializedRadius_guards`: the budgets satisfy the grade
  guards.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 9 to 13.
-/

public section

section

/-! Named direct-forward budgets at the canonical source radius. -/

noncomputable section

namespace Euler.PacketTerminalDatum

open Euler.PacketCylinderField Euler.PacketProfileRecursion Euler.ParameterWordGevrey
  Euler.PacketForwardCommonRadius

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Euler.TransversePacketProvider.Data U}
  {M : Euler.MeanPacketProvider.Data} {Rm Tc : ℝ} {O : Operators}
  {C : CoefficientData period Tc O}
  (LM : Euler.MeanPacketProvider.Budget M 6 Rm)
  (L : Euler.TransversePacketForward.Budget D (Fin 4) 6)
  (NB : Euler.TransversePacketJoin.NormalBudget D 6 L.R)
  (BC : CoefficientBudget C) (δ : ℝ) (ξ : U)

/-- The canonical radius of the forward branch. -/
abbrev forwardInitializedRadius : ℝ := Euler.PacketForwardRadius.canonicalRadius L LM NB BC δ ξ

/-- The forward radius is at most the canonical radius. -/
theorem forward_le_initializedRadius : L.R ≤ forwardInitializedRadius LM L NB BC δ ξ :=
  (commonRadius_bounds LM L NB BC (wordCost (Fin 4) 6 δ*‖ξ‖) (wordRadius (Fin 4) δ)).2.1

/-- The mean radius is at most the canonical radius. -/
theorem mean_le_forwardInitializedRadius : Rm ≤ forwardInitializedRadius LM L NB BC δ ξ :=
  (commonRadius_bounds LM L NB BC (wordCost (Fin 4) 6 δ*‖ξ‖) (wordRadius (Fin 4) δ)).1

/-- The forward budget at the canonical radius. -/
@[expose] def forwardInitializedLinearBudget : Euler.TransversePacketForward.Budget D (Fin 4) 6 :=
  L.enlargeRadius (forwardInitializedRadius LM L NB BC δ ξ)
    (forward_le_initializedRadius LM L NB BC δ ξ)

/-- The normal budget at the canonical radius. -/
def forwardInitializedNormalBudget : Euler.TransversePacketJoin.NormalBudget D 6
    (forwardInitializedRadius LM L NB BC δ ξ) :=
  NB.enlargeRadius (forwardInitializedRadius LM L NB BC δ ξ)
    (forward_le_initializedRadius LM L NB BC δ ξ)

/-- The mean budget at the canonical radius. -/
def forwardInitializedMeanBudget : Euler.MeanPacketProvider.Budget M 6
    (forwardInitializedRadius LM L NB BC δ ξ) :=
  LM.enlargeRadius (forwardInitializedRadius LM L NB BC δ ξ)
    (mean_le_forwardInitializedRadius LM L NB BC δ ξ)

/-- The budgets at the canonical radius satisfy their guards. -/
private theorem forwardInitializedRadius_guards :
    Euler.TransversePacketForward.Budget.GradeGuards (P := period)
      (forwardInitializedLinearBudget LM L NB BC δ ξ)
      (forwardInitializedNormalBudget LM L NB BC δ ξ) 1 ∧
    Euler.MeanPacketProvider.Budget.GradeGuards (forwardInitializedMeanBudget LM L NB BC δ ξ) ∧
    Euler.TransversePacketForward.Budget.GradeGuards (P := period)
      (forwardInitializedLinearBudget LM L NB BC δ ξ)
      (forwardInitializedNormalBudget LM L NB BC δ ξ)
      (wordCost (Fin 4) 6 δ*‖ξ‖) ∧
    wordRadius (Fin 4) δ ≤ forwardInitializedRadius LM L NB BC δ ξ ∧
    BC.termCost ≤ forwardInitializedRadius LM L NB BC δ ξ ∧
    sobolevCoefficientRadius (Fin 4) BC.Rc ≤ forwardInitializedRadius LM L NB BC δ ξ := by
  obtain ⟨_, _, hm, hf, hp, hc, hr, ht⟩ := commonRadius_guards LM L NB BC
    (wordCost (Fin 4) 6 δ*‖ξ‖) (wordRadius (Fin 4) δ)
    (mul_nonneg (wordCost_nonneg 6 δ) (norm_nonneg ξ))
    (forwardInitializedRadius LM L NB BC δ ξ) le_rfl
  exact ⟨hf, hm, hp, ht, hc, hr⟩

end Euler.PacketTerminalDatum

end

end

section

/-! The zero-history budgets at the canonical radius as a uniform source budget. -/

noncomputable section

namespace Euler.PacketTerminalDatum

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketCylinderField
  Euler.PacketProfileRecursion Euler.PacketTimeProfile
open scoped ContDiff

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T)
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ) (hα : 0 < α)
  (L : Euler.TransversePacketForward.Budget D (Fin 4) 6)
  (NB : Euler.TransversePacketJoin.NormalBudget D 6 L.R)
  {Rm : ℝ} (LM : Euler.MeanPacketProvider.Budget M 6 Rm)
  (W : ℝ)
  (hW : Euler.PacketForwardRadius.RadiusPrimitives L LM NB
    (sourceCoefficientBudget M (.forward (InitialData.zero period D)) hTime NB) δ ξ W)
  (hprofile : ∀ t, α * L.g t ≤ W)

/-- The zero-history packet budgets at the canonical radius, with the grade scales of `α g`. -/
@[expose] def forwardCanonicalBudget : ForwardPacketBudget M hTime δ ξ α :=
  let BC := sourceCoefficientBudget M (.forward (InitialData.zero period D)) hTime NB
  have guards :
    Euler.TransversePacketForward.Budget.GradeGuards (P := period)
      (forwardInitializedLinearBudget LM L NB BC δ ξ)
      (forwardInitializedNormalBudget LM L NB BC δ ξ) 1 ∧
    Euler.MeanPacketProvider.Budget.GradeGuards (forwardInitializedMeanBudget LM L NB BC δ ξ) ∧
    Euler.TransversePacketForward.Budget.GradeGuards (P := period)
      (forwardInitializedLinearBudget LM L NB BC δ ξ)
      (forwardInitializedNormalBudget LM L NB BC δ ξ)
      (wordCost (Fin 4) 6 δ*‖ξ‖) ∧
    wordRadius (Fin 4) δ ≤ forwardInitializedRadius LM L NB BC δ ξ ∧
    BC.termCost ≤ forwardInitializedRadius LM L NB BC δ ξ ∧
    Euler.ParameterWordGevrey.sobolevCoefficientRadius (Fin 4) BC.Rc ≤
      forwardInitializedRadius LM L NB BC δ ξ := (by
    exact forwardInitializedRadius_guards LM L NB BC δ ξ)
  { forward := forwardInitializedLinearBudget LM L NB BC δ ξ
    normal := forwardInitializedNormalBudget LM L NB BC δ ξ
    guards := guards.1
    mean := forwardInitializedMeanBudget LM L NB BC δ ξ
    mean_guards := guards.2.1
    coefficients := BC
    coefficientRadius_le := guards.2.2.2.2.2
    termCost_le := guards.2.2.2.2.1
    delta_le_one := hδ1
    alpha_pos := hα
    wordRadius_le := guards.2.2.2.1
    primary_guards := guards.2.2.1
    scales := Scales.ofTimeProfile L.g L.positive hTime.symm α hα
    growth := Scales.ofTimeProfile_growth L.g L.positive hTime.symm α hα }

/-- The budgets of the zero-history branch at the canonical radius as a uniform source budget. -/
@[expose] def forwardUniformSource :
    UniformSourceBudget M hTime (.forward (InitialData.zero period D))
      (forwardInitializedPrimary D δ hδ ξ hs α) α hα W :=
  let P := forwardCanonicalBudget M D hTime δ hδ1 ξ α hα L NB LM
  have hE := Euler.PacketInitializedCost.envelope_bounds W (zero_le_one.trans hW.one)
  { g := L.g
    g_pos := L.positive
    R := P.forward.R
    one_le_radius := P.forward.radius_one
    grade := by exact P.forward.forward_gradeBudget P.normal P.guards
    mean := P.mean
    mean_guards := P.mean_guards
    coefficients := P.coefficients
    coefficientRadius_le := P.coefficientRadius_le
    termCost_le := P.termCost_le
    primary := forwardInitialized_primary_budget M D hTime δ hδ ξ hs α P
    normal := P.normal
    frame := L.toSourceBudget
    correction := L.correctionCoefficients NB period
    one_le_bound := hW.one
    total_time := hW.total_time
    profile_le := hprofile
    radius_le := (Euler.PacketForwardRadius.canonicalRadius_le_envelope L LM NB _ δ ξ W hδ hW).trans
      hE.2.2.1
    termCost_le_bound := hW.coefficient_cost
    correction_le := (L.correctionCoefficients_primitive_bound NB period W hW.one hW.forward_radius
      hW.normal_radius hW.forward_frame hW.forward_first hW.normal_amplitude).mono D period hE.2.2.2
    frameRadius_le := hW.forward_radius
    frameAmplitude_le := hW.forward_frame
    normalRadius_le := by exact hW.normal_radius
    normalAmplitude_le := by exact hW.normal_amplitude
    normalInverse_le := by exact hW.normal_inverse }

end Euler.PacketTerminalDatum

end

end
