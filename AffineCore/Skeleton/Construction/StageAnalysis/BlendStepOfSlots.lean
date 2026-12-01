/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.Step

public import AffineCore.Skeleton.Construction.StageAnalysis.StepHeadsAux
public import AffineCore.Skeleton.Leaves.SlotsRec
public import AffineCore.Skeleton.Leaves.BlendSlots
import AffineCore.Skeleton.Construction.StageAnalysis.BlendStanding

/-!
# Step B under the standing slots

We prove `blendStep_of_preStanding` for `BlendStepStatement.proof`: Step B of Lemma S at stage
`n + 1` (`StageAnalysis.BlendStep`, the layer below, the drift, the tracking and the steer data of
the blend) along every member of the kick family, from the pre-standing hypotheses, the leaf slots
and the leaves for the slope band at `t_a`, the blend gain, the tracking letters and the sharp rate.
-/

public section

noncomputable section

open Set

namespace AffineCore.Construction.StageAnalysis.BlendStepOfSlots

open AffineCore.Leaves AffineCore.StageAnalysis AffineCore.Protocol AffineCore.Protocol.StageSetup
open AffineCore.Skeleton AffineCore.Skeleton.StageAux
open AffineCore.Skeleton.StageAux.GenStandingOf AffineCore.Construction.StageAnalysis

/-- Step B at stage `n + 1` along every member of the kick family with `λ ∈ [0, λ_max]` and up to
every time `t'`, from the pre-standing hypotheses and the slot and leaf inputs. -/
theorem blendStep_of_preStanding (hGH : GenHeads recordOf) (hBF : BoxFactsSlot) (hGS : GenSchedSlot)
    (hCF : ConstsFactsOfLetters) {W : StageWindows} {L : StageLetters}
    {P : DesignParams} {ε εs N1 : ℝ} {k : ℕ → ℕ} {n : ℕ}
    (s : GenSlots.GenPreStanding W L P ε εs N1 k n)
    (hSB : SlopeBandTaRec) (hGn : BlendGainRec) (hTL : TrackLettersRec)
    (hXL : BlendTrackLettersRec) (hRS : BlendRateSharpRec) :
    ∀ lam ∈ Icc 0 ((Protocol.readout W P N1 k).lamMax P N1 k (n + 1)), ∀ t' : ℝ,
      BlendStep W L P ε εs N1 k (Protocol.familyReadout W P N1 k (n + 1) lam) (n + 1) t' := by
  have hst := genStanding_of_pre hBF hGS hCF s
  have hC := Step.conclusions_at recordOf hGH (genLeafData W L P ε εs N1 k n) hst
  intro lam hlam t'
  have hl := StepHeadsAux.lam_mem_setup hlam
  have hSBd := hSB _ hst
    (fun t ht ↦ (Boxes.toRunData_recovered _ _).1 (hC.growth_recovered t ht)) hC.growth_solves
  obtain ⟨hsol, hpre0, hpre, hGs, hhit, -, -, -⟩ :=
    BlendStanding.trackInputs_of_conclusions _ hst hC
  have hGnd := hGn _ hst hsol hpre0 hpre hGs hhit hSBd (hTL _ hst) (hXL _ hst)
  exact BlendStanding.blendStep_of_slopeBand_gain (genLeafData W L P ε εs N1 k n)
      hst hC hSBd hGnd
    (hTL _ hst) (hXL _ hst) (hRS _ hst) lam hl t'

end AffineCore.Construction.StageAnalysis.BlendStepOfSlots
