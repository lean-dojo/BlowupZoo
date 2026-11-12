/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05CloseRec
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.CarryFromSteps
import AffineCore.Skeleton.Framework.StageAux.ShearMass
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesB
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesHCS

/-!
# Carrying the facts to the next stage

We prove `LemSGenCloseCarryRec`, the close leaf that, once a generic stage has run, delivers the
carried facts `CloseStep.CarryFacts` at readout stage `j + 1`, the bounds on the older layers over
the window `[tIn (j + 1), tIn (j + 2)]` of the stage just run. They come from the statements of the
induction step (`StepHIi`, `StepHIii`, `StepHVi`), the landing values, the root, the steer masses
and the closure.
-/

public section

namespace AffineCore.Leaves

open LemmaS

namespace LemSGenCloseCarryRec

open Set Skeleton Skeleton.StageAux Protocol Protocol.StageSetup

/-- The blend of stage `j + 1` lasts exactly `1/Γ`: `t₁ - t_a = Γ⁻¹`. -/
private theorem tOne_sub_tA (d : LeafData) :
    d.S.tOne (d.j + 1) - d.S.tA (d.j + 1) = (d.S.Gam d.P d.N1 d.k (d.j + 1))⁻¹ := by
  change (Protocol.readout d.W d.P d.N1 d.k).tOne (d.j + 1) -
      (Protocol.readout d.W d.P d.N1 d.k).tA (d.j + 1) =
    ((Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1))⁻¹
  rw [ReadoutDict.readout_tOne_succ_eq, ReadoutNumbering.readout_tA_setup _ _ _ _ (Nat.succ_pos _),
    Nat.succ_sub_one, ReadoutDict.readout_Gam_succ]
  change (Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).ta _ _ +
      (Readout.inputs (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).blendLen /
        (Readout.inputs (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).Gam -
      (Readout.stageSetup (Protocol.protocolData d.W.CS d.P d.N1 d.k) d.j).ta _ _ = _
  rw [ReadoutDict.inputs_blendLen, one_div]
  ring

/-- The carried facts of stage `j + 1` follow from the stage conclusions, the time facts and the
induction step statements at stage `j + 1`. -/
private theorem of_statements (d : LeafData) (hst : GenStanding d) {R : LeafData → StageBoxLists}
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) ((R d).runData d.pd d.j))
    (hT : CloseStep.TimesFacts d.C d.P d.N1 d.k d.S (d.j + 1))
    (hidx : Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hii : LemmaS.StepHIi d.W d.L d.P d.eps d.epsS d.N1 d.k d.S (d.j + 1))
    (hiii : LemmaS.StepHIii d.W d.L d.P d.epsS d.N1 d.k d.S (d.j + 1))
    (hvi : LemmaS.StepHVi d.W d.L d.P d.eps d.epsS d.N1 d.k d.S (d.j + 1))
    (hLV : LemmaS.LandingValues d.W d.L d.P d.epsS d.N1 d.k d.S (d.j + 1))
    (hroot : LemmaS.Root d.W d.L d.P d.epsS d.N1 d.k (d.j + 1))
    (hSM : LemmaS.SteerMasses d.W d.L d.P d.epsS d.N1 d.k (d.j + 1))
    (hCl : LemmaS.Closure d.W d.L d.P d.eps d.epsS d.N1 d.k (d.j + 1)) :
    CloseStep.CarryFacts d.C d.P d.N1 d.k d.S (d.j + 1) := by
  obtain ⟨h1, h2, h3, hB⟩ := hT.times_new
  have hsm := ShearMass.shearMass_of_statements d.W d.L d.P d.eps d.epsS d.N1 d.k hst.one_le hC
    (hst.idx d.j (Nat.lt_succ_self _)).1 hidx hroot hSM hCl hiii ⟨h1.le, h2.le, h3.le⟩
    (tOne_sub_tA d) hT.ramp_done_new.1 (hst.hH.sigma_pos d.j (Nat.lt_succ_self _)) hst.hεs.le
    hst.hDom.kDsym_dom1
  rw [hst.hCdef]
  exact CarryFromSteps.carryFacts_of_steps' hii hiii hvi hLV hB hsm

end LemSGenCloseCarryRec

/-- At every generic stage in standing, under the close statements, with the facts of Lemma S up to
the start `tIn (j + 1)` of the stage, the stage conclusions, the time and schedule facts and the
stage index, the carried facts of stage `j + 1` hold. -/
theorem LemSGenCloseCarryRec.proof : LemSGenCloseCarryRec := by
  intro d hst hS _ hC hT _ hidx
  have up := Skeleton.StageAux.CloseInstancesB.upperAt_top d hst hC hidx hS
  have lo := Skeleton.StageAux.CloseInstances.lowerAt_top' d hst hC hS
  exact Leaves.LemSGenCloseCarryRec.of_statements d hst hC hT hidx up.holdOlderLayers
      up.holdLayerBelow
    up.holdLengths up.landingValues up.root up.steerMasses lo.clos

end AffineCore.Leaves
