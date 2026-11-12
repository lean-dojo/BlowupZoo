/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cutoffs.Spatial
public import Euler.Packets.Source.ProfileBudgets
public import Euler.Packets.Forward.Primary.Bounds
import Euler.Packets.Forward.ForcedBounds
import Euler.Packets.Profile.Budget.TimeChange

/-!
# Profiles of the zero-history packet

The zero-history source recursion starts from the compact periodic wave with data `α ξ`. Every
later forcing and solution is constructed. Under the budgets of `ForwardPacketBudget` the primary
budget follows from the datum, and every grade has a budget.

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
  Euler.PacketProfileRecursion Euler.PacketTimeProfile Euler.ParameterWordGevrey

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T)
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

/-- The zero-history primary with data `α ξ`. -/
abbrev forwardInitializedPrimary : Solution period D 0 :=
  Euler.PacketForwardPrimary.solution D (initialData D δ hδ (α • ξ) hs)

/-- The zero-history profiles with primary datum `α ξ`. -/
@[expose] def forwardInitializedProfiles : ℕ → Profile :=
  sourceProfiles M (.forward (InitialData.zero period D)) (forwardInitializedPrimary D δ hδ ξ hs α)

/-- Regularity of the zero-history profiles. -/
@[expose] def forwardInitializedProfileWitness (p : ℕ) :
    ProfileRegularity period M.T M.T_pos.le D.support
        (forwardInitializedProfiles M D δ hδ ξ hs α p) :=
  sourceProfileWitness M hTime _ _ p

/-- The budgets of the zero-history packet with primary datum `α ξ` at one radius: the forward
and normal budgets with their grade guards at unit and at primary amplitude, the mean budget with
its guards, the budget of the source coefficients, and grade scales whose growth is `α g`. -/
structure ForwardPacketBudget (M : Euler.MeanPacketProvider.Data) {D : Data U} (hTime : M.T = D.T)
    (δ : ℝ) (ξ : U) (α : ℝ) where
  /-- The forward budget. -/
  forward : Euler.TransversePacketForward.Budget D (Fin 4) 6
  /-- The normal budget at the forward radius. -/
  normal : Euler.TransversePacketJoin.NormalBudget D 6 forward.R
  /-- The base grade costs of the transverse solver and normal correction fit the packet radius. -/
  guards : Euler.TransversePacketForward.Budget.GradeGuards (P := period) forward normal 1
  /-- The mean budget at the forward radius. -/
  mean : Euler.MeanPacketProvider.Budget M 6 forward.R
  /-- The mean velocity, time-derivative and pressure-gradient costs fit the mean radius. -/
  mean_guards : mean.GradeGuards
  /-- The budget of the source coefficients. -/
  coefficients : CoefficientBudget (sourceCoefficientData M (.forward (InitialData.zero period D))
    hTime)
  /-- The Fin 4 Sobolev source-coefficient radius fits the transverse packet radius. -/
  coefficientRadius_le : sobolevCoefficientRadius (Fin 4) coefficients.Rc ≤ forward.R
  /-- The source coefficient term cost fits the transverse packet radius. -/
  termCost_le : coefficients.termCost ≤ forward.R
  /-- The packet width δ is at most one. -/
  delta_le_one : δ ≤ 1
  /-- The growth rescaling factor α is strictly positive. -/
  alpha_pos : 0 < α
  /-- The Fin 4 spatial/angular word radius at width δ fits the packet radius. -/
  wordRadius_le : wordRadius (Fin 4) δ ≤ forward.R
  /-- The primary grade costs at terminal amplitude wordCost(Fin 4,6,δ)*‖ξ‖ fit the packet
  radius. -/
  primary_guards : Euler.TransversePacketForward.Budget.GradeGuards (P := period) forward normal
    (wordCost (Fin 4) 6 δ * ‖ξ‖)
  /-- The grade scales of the profiles. -/
  scales : Scales (Icc (0 : ℝ) M.T)
  /-- After identifying equal lifespans, the chosen grade growth profile is exactly α times the
  forward solver profile. -/
  growth : timeProfileChange scales.growth hTime = α • forward.g

variable (P : ForwardPacketBudget M hTime δ ξ α)

/-- The grade one budget of the zero-history primary. -/
theorem forwardInitialized_primary_budget :
    ProfileBudget ((ProfileRegularity.primary (forwardInitializedPrimary D δ hδ ξ hs α)
      (sourceOperators M (.forward (InitialData.zero period D))) rfl).changeTime hTime.symm
      M.T_pos.le) P.scales P.forward.R 1 := by
  have hg : (P.scales.changeTime hTime).growth=α • P.forward.g :=
    (P.scales.growth_changeTime hTime).trans P.growth
  have hM := (forwardPrimary_profile_budget P.forward P.normal δ hδ P.delta_le_one ξ hs α
    P.alpha_pos P.wordRadius_le P.primary_guards
    (sourceOperators M (.forward (InitialData.zero period D))) rfl (P.scales.changeTime hTime)
    hg).changeTime hTime.symm M.T_pos.le
  rwa [Scales.changeTime_roundtrip] at hM

/-- Every zero-history profile of grade at least one has a budget. -/
theorem forwardInitialized_profile_budgets (p : ℕ) (hp : 1 ≤ p) :
    ProfileBudget (forwardInitializedProfileWitness M D hTime δ hδ ξ hs α p) P.scales P.forward.R
      p :=
  sourceProfiles_budget M hTime _ _ P.forward.radius_one (P.forward.forward_gradeBudget P.normal
    P.guards) P.mean P.mean_guards P.coefficients P.coefficientRadius_le P.termCost_le P.scales α
    P.alpha_pos P.growth (forwardInitialized_primary_budget M D hTime δ hδ ξ hs α P) p hp

end Euler.PacketTerminalDatum
