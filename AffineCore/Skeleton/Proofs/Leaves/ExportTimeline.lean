/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05ExportRec
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesC
import AffineCore.Skeleton.Framework.StageAux.UpToGlue
import AffineCore.Skeleton.Framework.ReadoutDict
import AffineCore.Skeleton.Framework.StageAux.GenRowsH4

/-!
# Exporting the timeline

We prove `ExportTimelineStatement`, the export leaf that gives clause (b) of Lemma S, the timeline
of the stages, up to the landing time of stage `j + 1`.
-/

public section

noncomputable section

open Set

namespace AffineCore.Leaves

namespace ExportTimelineStatement

open Skeleton.StageAux

/-- The readout times of stage `n + 1`: `t₁ = t_a + 1/Γ` and `t_b = t₁ + (1 + 1/Λ)/Γ`. -/
private theorem exb_time_formulas (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (n : ℕ) :
    (Protocol.readout W P N1 k).tOne (n + 1) =
        (Protocol.readout W P N1 k).tA (n + 1) +
          ((Protocol.readout W P N1 k).Gam P N1 k (n + 1))⁻¹ ∧
      (Protocol.readout W P N1 k).tB (n + 1) =
        (Protocol.readout W P N1 k).tOne (n + 1) +
          ((Protocol.readout W P N1 k).Gam P N1 k (n + 1))⁻¹ *
            (1 + (SkeletonReadout.Lam P N1 k (n + 1))⁻¹) := by
  obtain ⟨-, etA, et1, etB, -⟩ := Bridge.stage_times_eq (Protocol.protocolData W.CS P N1 k) n
  rw [Bridge.readout_tOne_succ, Bridge.readout_tA_succ, Bridge.readout_tB_succ,
    Skeleton.ReadoutDict.readout_Gam_succ, Skeleton.ReadoutDict.readout_Lam_succ W, etA, et1, etB]
  constructor
  · change _ + _ / _ = _
    rw [show (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp =
      Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n from rfl,
      Skeleton.ReadoutDict.inputs_blendLen, one_div]
  · change _ + _ / _ = _
    rw [show (Protocol.Readout.stageSetup (Protocol.protocolData W.CS P N1 k) n).inp =
      Protocol.Readout.inputs (Protocol.protocolData W.CS P N1 k) n from rfl,
      Skeleton.ReadoutDict.inputs_steerLen, one_div, div_eq_inv_mul]

end ExportTimelineStatement

open Leaves.ExportTimelineStatement Skeleton.StageAux AffineCore.StageAnalysis in
/-- After a generic stage has run, the timeline of Lemma S holds up to its landing time. -/
theorem ExportTimelineStatement.proof : ExportTimelineStatement := by
  intro d hst hCS hC hT _hschedN hidxB hF
  obtain ⟨h1, hblk, hone, htwo⟩ := hF.b
  have H := hst.hH
  have hnew := hT.times_new
  obtain ⟨hm, lv, lo, up, -, sel⟩ := CloseInstancesC.instances_top d hst hCS hC hT hidxB
  have hlen := CloseInstancesC.stageLen_at d hst hT hm le_rfl
  refine ⟨h1, fun m hm1 hpb ↦ ?_, fun _ ↦ ?_, fun m hm2 hpb ↦ ?_⟩
  · rcases UpToGlue.plantedBefore_tB_cases H hnew hpb with hold | rfl
    · exact hblk m hm1 hold
    · exact ⟨hnew.1, hnew.2.1, hnew.2.2.1, hnew.2.2.2, hst.sched.Gam_pos, hst.sched.Lam_pos,
        exb_time_formulas d.W d.P d.N1 d.k d.j⟩
  · exact hone ((UpToGlue.plantedBefore_tIn_iff_of_hypH H).mpr (by have := hst.one_le; omega))
  · rcases UpToGlue.plantedBefore_tB_cases H hnew hpb with hold | rfl
    · exact htwo m hm2 hold
    · refine ⟨?_, ?_⟩
      · have hLG : 0 ≤ logGain d.P d.N1 d.k (d.j + 1) / d.S.Gam d.P d.N1 d.k (d.j + 1) :=
          div_nonneg hst.sched.logGain_pos.le hst.sched.Gam_pos.le
        exact GenRowsH4.relTol_memScaled_mono hst.hsmall.tau_eps hLG sel.hitG.2.1
      · rw [← hnew.2.2.2]; exact hlen

end AffineCore.Leaves

end
