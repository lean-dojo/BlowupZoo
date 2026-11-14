/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Statement.LemmaS.Steps
public import AffineCore.Skeleton.Leaves.R05Assembly
import AffineCore.Skeleton.Leaves.R05Facts
public import AffineCore.Skeleton.Leaves.R05Standing
public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Construction.LemmaS.StepGPrintedAux
import AffineCore.Skeleton.Construction.LemmaS.StepGTrackGoal
import AffineCore.Skeleton.Construction.LemmaS.StepGCoeffGoal
import AffineCore.Skeleton.Construction.LemmaS.StepGRatesReadback
import AffineCore.Skeleton.Framework.StageAux.StepGGoalDrift
import AffineCore.Skeleton.Framework.StageAux.StepGGoalTop
import AffineCore.Skeleton.Framework.StageAux.StepGGoalHit

/-!
# Step G along the kick family

We prove `StepGClosed`: at every later stage `m ≥ 2` and for every kick `λ ∈ [0, λmax]`, the readout
of the run with that kick satisfies all of Step G, the exact part, the box form, the hit in box
form, the reach and the tight bounds of the growth phase. The proof hands the stage schema leaves
`GenHeadsRec`, the slots `BoxFactsAtRec` and `GenSchedSlotRec`, `ConstsFactsOfLetters` and the
growth expansion leaves `Gexp*Rec` to `StepGPrintedAux.growthStepClosed_of_slots`.
-/

public section

namespace AffineCore.LemmaS
open AffineCore.Leaves AffineCore.Construction.LemmaS AffineCore.Skeleton.StageAux

/-- Under the standing hypotheses and the model links, every member of the kick family of every
stage `m ≥ 2` satisfies Step G. The tight part comes from the drift, coefficient, rate, tracking,
top pair and hit goals, which the growth expansion leaves `gexp_*_rec` feed. -/
theorem StepGClosed.proof (hGH : GenHeadsRec) (hBF : BoxFactsAtRec) (hGS : GenSchedSlotRec)
    (hCF : ConstsFactsOfLetters) (hAk : GexpWindowAkRec) (hwin : GexpWindowRec)
    (hgam : GexpGammaRec)
    (hu : GexpUstarRec) (he : GexpEigenRec) (hT : GexpTopPairRec)
    (hHTg : GexpHitTauOfGammaRec) :
    StepGClosed :=
  StepGPrintedAux.growthStepClosed_of_slots hGH hBF hGS hCF
    (fun d hst hC ↦ StepGGoalDrift.growthDrift_of_standing d hst hC)
    (fun d hst hC ↦ StepGCoeffGoal.goalCoeff_of_rows hAk hwin hgam hu he d hst hC)
    StepGRatesReadback.goalRates_of_standing
    (fun d hst hC ↦ StepGTrackGoal.goalTrack_of_rows hgam d hst hC)
    (StepGGoalTop.goalTop_of_rows hT hu)
    (fun d hst hC ↦ StepGGoalHit.goalHit_of_gamma d hst hC hHTg hgam)

end AffineCore.LemmaS
