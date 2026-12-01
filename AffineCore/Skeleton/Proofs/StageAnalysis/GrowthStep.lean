/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Statement.StageAnalysis.Steps
public import AffineCore.Skeleton.Leaves.R05Assembly
import AffineCore.Skeleton.Leaves.R05Facts
public import AffineCore.Skeleton.Leaves.R05Standing
public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthStepOfGoals
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthGoalTrack
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthGoalCoeff
import AffineCore.Skeleton.Construction.StageAnalysis.GrowthRatesReadback
import AffineCore.Skeleton.Framework.StageAux.GrowthGoalDrift
import AffineCore.Skeleton.Framework.StageAux.GrowthGoalTop
import AffineCore.Skeleton.Framework.StageAux.GrowthGoalHit

/-!
# Step G along the kick family

We prove `GrowthStepStatement`: at every later stage `m ≥ 2` and for every kick `λ ∈ [0, λmax]`, the
readout of the run with that kick satisfies all of Step G, the exact part, the box form, the hit in
box form, the reach and the tight bounds of the growth phase. The proof hands the stage schema
leaves `GenHeadsRec`, the slots `BoxFactsAtRec` and `GenSchedSlotRec`, `ConstsFactsOfLetters` and
the growth expansion leaves `Gexp*Rec` to `GrowthStepOfGoals.growthStepClosed_of_slots`.
-/

public section

namespace AffineCore.StageAnalysis
open AffineCore.Leaves AffineCore.Construction.StageAnalysis AffineCore.Skeleton.StageAux

/-- Under the standing hypotheses and the model links, every member of the kick family of every
stage `m ≥ 2` satisfies Step G. The tight part comes from the drift, coefficient, rate, tracking,
top pair and hit goals, which the growth expansion leaves `gexp_*_rec` feed. -/
theorem GrowthStepStatement.proof (hGH : GenHeadsRec) (hBF : BoxFactsAtRec) (hGS : GenSchedSlotRec)
    (hCF : ConstsFactsOfLetters) (hAk : GexpWindowAkRec) (hwin : GexpWindowRec)
    (hgam : GexpGammaRec)
    (hu : GexpUstarRec) (he : GexpEigenRec) (hT : GexpTopPairRec)
    (hHTg : GexpHitTauOfGammaRec) :
    GrowthStepStatement :=
  GrowthStepOfGoals.growthStepClosed_of_slots hGH hBF hGS hCF
    (fun d hst hC ↦ GrowthGoalDrift.growthDrift_of_standing d hst hC)
    (fun d hst hC ↦ GrowthGoalCoeff.goalCoeff_of_rows hAk hwin hgam hu he d hst hC)
    GrowthRatesReadback.goalRates_of_standing
    (fun d hst hC ↦ GrowthGoalTrack.goalTrack_of_rows hgam d hst hC)
    (GrowthGoalTop.goalTop_of_rows hT hu)
    (fun d hst hC ↦ GrowthGoalHit.goalHit_of_gamma d hst hC hHTg hgam)

end AffineCore.StageAnalysis
