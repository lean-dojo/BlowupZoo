/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Profile.Budget.TimeChange
import Euler.Analysis.Cutoffs.Spatial
public import Euler.Packets.Primary.Bounds.GradeBounds
public import Euler.Packets.Source.ProfileBudgets

/-!
# Profiles of the initialized packet

The terminal primary with initial data `α ξ` starts the joined recursion of §3.5. Under the
budgets of `InitializedPacketBudget` its grade one budget gives the budgets of all recursive
profiles.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketTerminalDatum

open Set Euler.SpatialCutoffs Euler.TransversePacketProvider Euler.PacketCylinderField
  Euler.PacketProfileRecursion Euler.PacketTimeProfile Euler.ParameterWordGevrey

variable (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (D : Data U) (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le))
  (δ : ℝ) (hδ : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ)

/-- The terminal primary with data `α ξ`. -/
abbrev initializedPrimary : Solution period D 0 :=
  Euler.TransversePacketPrimary.solution τ hτ hτT B (initialData D δ hδ (α • ξ) hs)

/-- The recursive profiles started from the terminal primary with data `α ξ`. -/
@[expose] def initializedProfiles : ℕ → Profile :=
  sourceProfiles M (Solver.joined τ hτ hτT B) (initializedPrimary D τ hτ hτT B δ hδ ξ hs α)

/-- Regularity of the initialized profiles. -/
@[expose] def initializedProfileWitness (p : ℕ) :
    ProfileRegularity period M.T M.T_pos.le D.support
      (initializedProfiles M D τ hτ hτT B δ hδ ξ hs α p) :=
  sourceProfileWitness M hTime _ _ p

/-- The budgets of the initialized packet with primary datum `α ξ` at one radius: the joined
budget with its primary budget, the normal budget, the grade guards at unit and at primary
amplitude, the mean budget with its guards, the budget of the source coefficients, and grade
scales whose growth is `α` times the full profile. -/
structure InitializedPacketBudget (M : Euler.MeanPacketProvider.Data) {D : Data U}
    (hTime : M.T = D.T) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
    (B : HistoryData (D.initial τ hτ hτT.le)) (δ : ℝ) (ξ : U) (α : ℝ) where
  /-- The joined budget. -/
  joined : Euler.TransversePacketJoin.Budget D τ hτ hτT (Fin 4) 6
  /-- The primary budget of the joined budget. -/
  primary : Euler.TransversePacketPrimary.Budget joined
  /-- The normal budget at the joined radius. -/
  normal : Euler.TransversePacketJoin.NormalBudget D 6 joined.R
  /-- The base grade costs of the transverse solver and normal correction fit the packet radius. -/
  guards : Euler.TransversePacketJoin.Budget.GradeGuards (P := period) joined normal
  /-- The mean budget at the joined radius. -/
  mean : Euler.MeanPacketProvider.Budget M 6 joined.R
  /-- The mean velocity, time-derivative and pressure-gradient costs fit the mean radius. -/
  mean_guards : mean.GradeGuards
  /-- The budget of the source coefficients. -/
  coefficients : CoefficientBudget (sourceCoefficientData M (Solver.joined (P := period) τ hτ hτT B)
    hTime)
  /-- The Fin 4 Sobolev source-coefficient radius fits the transverse packet radius. -/
  coefficientRadius_le : sobolevCoefficientRadius (Fin 4) coefficients.Rc ≤ joined.R
  /-- The source coefficient term cost fits the transverse packet radius. -/
  termCost_le : coefficients.termCost ≤ joined.R
  /-- The packet width δ is at most one. -/
  delta_le_one : δ ≤ 1
  /-- The growth rescaling factor α is strictly positive. -/
  alpha_pos : 0 < α
  /-- The Fin 4 spatial/angular word radius at width δ fits the packet radius. -/
  wordRadius_le : wordRadius (Fin 4) δ ≤ joined.R
  /-- The primary grade costs at terminal amplitude wordCost(Fin 4,6,δ)*‖ξ‖ fit the packet
  radius. -/
  primary_guards : Euler.TransversePacketPrimary.Budget.GradeGuards (P := period) primary normal
    (wordCost (Fin 4) 6 δ * ‖ξ‖)
  /-- The grade scales of the profiles. -/
  scales : Scales (Icc (0 : ℝ) M.T)
  /-- After identifying equal lifespans, the chosen grade growth profile is exactly α times the
  full joined solver profile. -/
  growth : timeProfileChange scales.growth hTime = α • joined.fullProfile

variable (P : InitializedPacketBudget M hTime τ hτ hτT B δ ξ α)

/-- The grade one budget of the terminal primary. -/
theorem initializedPrimary_budget :
    ProfileBudget ((ProfileRegularity.primary (initializedPrimary D τ hτ hτT B δ hδ ξ hs α)
      (sourceOperators M (Solver.joined τ hτ hτT B)) rfl).changeTime hTime.symm M.T_pos.le)
      P.scales P.joined.R 1 := by
  have hg : (P.scales.changeTime hTime).growth=α • P.joined.fullProfile :=
    (P.scales.growth_changeTime hTime).trans P.growth
  have hM := (primary_profile_budget (B := B) P.primary P.normal δ hδ P.delta_le_one ξ hs α
    P.alpha_pos
    P.wordRadius_le P.primary_guards (sourceOperators M (Solver.joined τ hτ hτT B)) rfl
    (P.scales.changeTime hTime) hg).changeTime hTime.symm M.T_pos.le
  rwa [Scales.changeTime_roundtrip] at hM

/-- Every initialized profile of grade at least one has a budget. -/
theorem initialized_profile_budgets (p : ℕ) (hp : 1 ≤ p) :
    ProfileBudget (initializedProfileWitness M D hTime τ hτ hτT B δ hδ ξ hs α p) P.scales P.joined.R
      p :=
  sourceProfiles_budget M hTime _ _ P.joined.radius_bounds.1
    (P.joined.gradeBudget P.normal P.guards) P.mean P.mean_guards P.coefficients
    P.coefficientRadius_le P.termCost_le P.scales α P.alpha_pos P.growth
    (initializedPrimary_budget M D hTime τ hτ hτT B δ hδ ξ hs α P) p hp

end Euler.PacketTerminalDatum
