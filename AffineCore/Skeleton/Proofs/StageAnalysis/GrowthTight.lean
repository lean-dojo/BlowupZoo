/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Construction.StageAnalysis.GrowthBox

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
import AffineCore.Skeleton.Framework.StageAux.GenStandingOf

/-!
# The tight part of Step G along the kick family

We prove `GrowthTightStatement`: at every later stage and for every kick, the growth phase satisfies
the drift, coefficient, rate, tracking, top pair and hit bounds of Step G. The proof builds the
generic leaf datum of the stage, gets its standing from `GenStandingOf.genStanding_of_pre`, applies
the stage schema with `Skeleton.Step.conclusions_at`, and feeds the six goals to
`GrowthStepOfGoals.goalTight_of`.
-/

public section

open Set

namespace AffineCore.StageAnalysis
open AffineCore.Leaves AffineCore.Construction.StageAnalysis AffineCore.Skeleton.StageAux

/-- The six tight bounds of Step G hold along every member of the kick family of every stage
`m ≥ 2`. The growth expansion leaves `gexp_*_rec` supply the windows for the coefficients, the rate
`Γ_m`, the growing mode `u*`, the eigen ratio, the top pair and the hitting time. -/
theorem GrowthTightStatement.proof (hGH : GenHeadsRec) (hBF : BoxFactsAtRec)
    (hGS : GenSchedSlotRec)
    (hCF : ConstsFactsOfLetters) (hAk : GexpWindowAkRec) (hwin : GexpWindowRec)
    (hgam : GexpGammaRec)
    (hu : GexpUstarRec) (he : GexpEigenRec) (hT : GexpTopPairRec)
    (hHTg : GexpHitTauOfGammaRec) :
    GrowthTightStatement := by
  intro W L P ε εs N1 k hW hL hLD hP hPW hε hεle hεs hSE hML hk hSFw m hm hND hHb
      hNDb hH lam hlam t'
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have s := GrowthBox.preStanding_of_heads hW hL hLD hP hPW hε hεle hεs hSE hML hk hSFw
      (by omega) hHb hNDb hH
  have hst := GenStandingOf.genStanding_of_pre hBF hGS hCF s
  have hC := AffineCore.Skeleton.Step.conclusions_at recordOf hGH _ hst
  exact GrowthStepOfGoals.goalTight_of (GenStandingOf.genLeafData W L P ε εs N1 k n)
    (GrowthGoalDrift.growthDrift_of_standing _ hst hC)
      (GrowthGoalCoeff.goalCoeff_of_rows hAk hwin hgam hu he _ hst hC)
    (GrowthRatesReadback.goalRates_of_standing _ hst hC)
      (GrowthGoalTrack.goalTrack_of_rows hgam _ hst hC)
    (GrowthGoalTop.goalTop_of_rows hT hu _ hst hC)
      (GrowthGoalHit.goalHit_of_gamma _ hst hC hHTg hgam) lam hlam t'

end AffineCore.StageAnalysis
