/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05CloseRec
import AffineCore.Skeleton.Framework.StageAux.InitGeneric
import AffineCore.Skeleton.Framework.ReadoutDict

/-!
# The first planting time precedes the next one

We prove `LemSGenCloseTinLeRec`, the close leaf giving `t_in(1) ≤ t_in(j + 1)` after a generic stage
has run.
-/

public section

open Set

namespace AffineCore.Leaves

namespace LemSGenCloseTinLeRec

/-- In standing the blend and steer lengths of the stage, divided by `Γ`, are positive. -/
theorem lengths_pos (d : LeafData) (hst : GenStanding d) :
    0 < (Protocol.Readout.stageSetup d.pd d.j).inp.blendLen /
      (Protocol.Readout.stageSetup d.pd d.j).inp.Gam ∧
      0 < (Protocol.Readout.stageSetup d.pd d.j).inp.steerLen /
        (Protocol.Readout.stageSetup d.pd d.j).inp.Gam := by
  have hG : 0 < (Protocol.Readout.inputs d.pd d.j).Gam := by
    have h : 0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k (d.j + 1) := hst.sched.Gam_pos
    rw [Skeleton.ReadoutDict.readout_Gam_succ] at h
    exact h
  have hL : 0 < (Protocol.Readout.inputs d.pd d.j).Lam := by
    have h := hst.sched.Lam_pos
    rw [Skeleton.ReadoutDict.readout_Lam_succ d.W d.P d.N1 d.k d.j] at h
    exact h
  have hb : (Protocol.Readout.inputs d.pd d.j).blendLen = 1 :=
    Skeleton.ReadoutDict.inputs_blendLen d.W d.P d.N1 d.k d.j
  have hs : (Protocol.Readout.inputs d.pd d.j).steerLen =
      1 + 1 / (Protocol.Readout.inputs d.pd d.j).Lam :=
    Skeleton.ReadoutDict.inputs_steerLen d.W d.P d.N1 d.k d.j
  change 0 < (Protocol.Readout.inputs d.pd d.j).blendLen / (Protocol.Readout.inputs d.pd d.j).Gam ∧
    0 < (Protocol.Readout.inputs d.pd d.j).steerLen / (Protocol.Readout.inputs d.pd d.j).Gam
  rw [hb, hs]
  exact ⟨div_pos one_pos hG, div_pos (by positivity) hG⟩

end LemSGenCloseTinLeRec

open Leaves.LemSGenCloseTinLeRec in
/-- At every generic stage in standing the first planting time is at most the next planting time. -/
theorem LemSGenCloseTinLeRec.proof : LemSGenCloseTinLeRec := by
  intro d hst _ _ hC
  have hj := hst.one_le
  have hpos := lengths_pos d hst
  have h1 : d.pd.H0.tin = d.S.tIn 1 := by rfl
  have h2 : d.S.tIn 1 ≤ d.S.tIn (d.j + 1) :=
    Skeleton.StageAux.InitGeneric.tIn_one_le hst.hH (d.j + 1) (by omega) le_rfl
  have h3 : d.S.tIn (d.j + 1) = (Protocol.Readout.stageSetup d.pd d.j).tin :=
    Skeleton.StageAux.Bridge.readout_tIn_succ d.W d.P d.N1 d.k d.j
  have h4 : Protocol.Readout.tIn d.pd (d.j + 1) =
      (Protocol.Readout.stageSetup d.pd d.j).tb d.pd.pr d.pd.th := rfl
  have hta := hC.ta_mem.1
  rw [h1, h4]
  refine h2.trans ?_
  rw [h3]
  change _ ≤ (Protocol.Readout.stageSetup d.pd d.j).ta d.pd.pr d.pd.th + _ + _
  linarith [hpos.1, hpos.2]

end AffineCore.Leaves
