/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.FrameBelow
import AffineCore.Skeleton.Framework.StageAux.PsidotWindow
import AffineCore.Skeleton.Statement.StageAnalysis.Induction
import AffineCore.Skeleton.Framework.StageAux.StretchBelow
public import AffineCore.Skeleton.Framework.StageAux.CloseInstancesHCS
import AffineCore.Skeleton.Proofs.StageAnalysis.HoldTimeline

/-!
# Step H (viii) at the top layer

We prove step H (viii), the mass part and the frame part, for the top layer `j + 1` of a leaf datum.
`holdFrames_top` assembles it from the closing instances, the frames up to `tIn (j + 1)` extended
over the stage of layer `j + 1`, and the stretch bounds `‖ζ‖ ∈ [1 - kZetaLen εs, 3/2 + kZetaLen εs]`
on the older layers. `holdFrames_top_of_upTo` takes the stretch from `StretchBelow` and the frames
from the loop facts of Lemma S up to `tIn (j + 1)`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace StepHviiiTop

open Protocol Protocol.StageSetup Leaves StageAnalysis

/-- Step H (viii) at layer `j + 1`, in standing, with the stage conclusions, the stage index `j + 1`
at the next planting, the closed statements, the schedule facts, the stretch bounds on the covectors
of the layers up to `j + 1` and the frames up to `tIn (j + 1)`. -/
private theorem holdFrames_top (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hidxB : Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hCS : CloseStatements)
    (hSn : SchedFacts d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (d.j + 1))
    (hstretch : ∀ j : ℕ, 1 ≤ j → j ≤ d.j + 1 →
      ∀ t ∈ Icc ((Protocol.readout d.W d.P d.N1 d.k).tIn j)
        ((Protocol.readout d.W d.P d.N1 d.k).tB (d.j + 1)),
        1 - d.L.kZetaLen * d.epsS ≤ ‖(Protocol.readout d.W d.P d.N1 d.k).zeta j t‖ ∧
        ‖(Protocol.readout d.W d.P d.N1 d.k).zeta j t‖ ≤ 3 / 2 + d.L.kZetaLen * d.epsS)
    (hF : Leaves.FramesUpTo d.S d.P d.N1 d.k d.j (d.S.tIn (d.j + 1))) :
    HoldFrames d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (d.j + 1) := by
  have hm : 2 ≤ d.j + 1 := by have := hst.one_le; omega
  have lo := CloseInstances.lowerAt_top' d hst hC hCS
  have lv := CloseInstancesB.liveAt_top d hst hC hidxB
  have up := CloseInstancesB.upperAt_of d hst hCS hm lv lo
  obtain ⟨-, -, -, -, -, -, -, hlen⟩ := up.holdTimeline
  have hfal : FamilyAtLam d.W d.P d.N1 d.k (d.j + 1) := up.root.2.2.2.2.2.2
  have sel := CloseInstancesC.selectedAt_of d hst hm le_rfl lv lo hfal hlen
  have hreg : RegularInputs d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j) := by
    have h := CloseInstancesC.regularInputs_at d hst hm le_rfl
    rwa [Nat.add_sub_cancel] at h
  have hσ : 0 < (Protocol.readout d.W d.P d.N1 d.k).sigma d.j := hst.hH.sigma_pos d.j (by omega)
  have hCS0 : 0 < d.W.CS := zero_lt_one.trans hst.hW.CS_gt
  have hΓ' : 0 ≤ (Readout.inputs d.pd (d.j + 1)).Gam := by
    have h := StageAnalysis.HoldTimelineStatement.inputs_Gam d.W d.P d.N1 d.k d.j
    rw [show Readout.inputs d.pd (d.j + 1) =
        Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) (d.j + 1) from rfl, h]
    exact hSn.Gam_pos.le
  have hΛ' : 0 ≤ (Readout.inputs d.pd (d.j + 1)).Lam := by
    have h := StageAnalysis.HoldTimelineStatement.inputs_Lam d.W d.P d.N1 d.k d.j
    rw [show Readout.inputs d.pd (d.j + 1) =
        Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) (d.j + 1) from rfl, h]
    exact hSn.Lam_pos.le
  have hh' : 0 ≤ (Readout.inputs d.pd (d.j + 1)).horizon := by
    have h := StageAnalysis.HoldTimelineStatement.inputs_horizon d.W d.P d.N1 d.k d.j
    rw [show Readout.inputs d.pd (d.j + 1) =
        Readout.inputs (protocolData d.W.CS d.P d.N1 d.k) (d.j + 1) from rfl, h]
    exact div_nonneg hCS0.le hσ.le
  have hpsidot := PsidotWindow.psidot_continuousOn_window d hst hC hidxB hreg hΓ' hΛ' hh'
  have hF' := FrameBelow.framesUpTo_extend d hst hC sel up.root hpsidot hF
  have hframeBelow : CloseInstancesB.FrameBelow d (d.j + 1) :=
    fun j hj hjm ↦ FrameBelow.isStrainFlow_of_framesUpTo hF' hj hjm.le
  have hframeTop := FrameBelow.isStrainFlow_of_framesUpTo hF' (j := d.j + 1) (by omega) le_rfl
  have hx1 : ∀ n : ℕ, 1 ≤ n → n ≤ d.j + 1 →
      NoDefault d.pd.pr d.pd.th (Readout.stageSetup d.pd (n - 1)) :=
    fun n h1 h2 ↦ CloseInstances.noDefault_at d hst hC (by omega)
  have hx2 : ∀ n : ℕ, 1 ≤ n → n ≤ d.j + 1 →
      ∀ t ∈ Set.Ico ((Protocol.readout d.W d.P d.N1 d.k).tIn n)
        ((Protocol.readout d.W d.P d.N1 d.k).tB n),
        Readout.stageIndex d.pd t = n - 1 :=
    fun n h1 h2 ↦ CloseInstances.idx0_at d hst h1 h2
  exact CloseInstancesB.holdFrames_of_instances d hst hCS hm lv lo up hx1 hx2 hframeBelow
      hframeTop hstretch

/-- In standing every layer up to `j` was planted before `tIn (j + 1)`. -/
private theorem plantedBefore_top (d : LeafData) (hst : GenStanding d) :
    PlantedBefore (Protocol.readout d.W d.P d.N1 d.k)
      ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1)) d.j := by
  have htimes := hst.hH.times
  have step : ∀ i : ℕ, 1 ≤ i → i < d.j + 1 →
      (Protocol.readout d.W d.P d.N1 d.k).tIn i <
        (Protocol.readout d.W d.P d.N1 d.k).tIn (i + 1) := by
    intro i h1 h2
    obtain ⟨a, b, c, e⟩ := htimes i h1 h2
    exact (a.trans (b.trans c)).trans_eq e
  have chain : ∀ kk i : ℕ, 1 ≤ i → i + kk ≤ d.j →
      (Protocol.readout d.W d.P d.N1 d.k).tIn i <
        (Protocol.readout d.W d.P d.N1 d.k).tIn (i + kk + 1) := by
    intro kk
    induction kk with
    | zero => intro i h1 h2; simpa using step i h1 (by omega)
    | succ kk ih =>
      intro i h1 h2
      have h := ih i h1 (by omega)
      have h' := step (i + kk + 1) (by omega) (by omega)
      rw [show i + (kk + 1) + 1 = i + kk + 1 + 1 from by omega]
      exact h.trans h'
  intro i h1 h2
  have h := chain (d.j - i) i h1 (by omega)
  rwa [show i + (d.j - i) + 1 = d.j + 1 from by omega] at h

/-- The loop facts of Lemma S up to `tIn (j + 1)` give the frames of the layers up to `j` at that
time. -/
private theorem framesUpTo_of_loop (d : LeafData) (hst : GenStanding d)
    (hloop : LoopEquationsUpTo d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k)
      ((Protocol.readout d.W d.P d.N1 d.k).tIn (d.j + 1))) :
    Leaves.FramesUpTo d.S d.P d.N1 d.k d.j (d.S.tIn (d.j + 1)) :=
  fun j hj hjn ↦ (hloop.1 j hj (fun i h1 h2 ↦ plantedBefore_top d hst i h1 (h2.trans hjn))).2.2.2.2

/-- Step H (viii) at layer `j + 1` from the facts of Lemma S up to `tIn (j + 1)`, in standing, with
the stage conclusions, the stage index at the next planting, the closed statements and the schedule
facts. -/
theorem holdFrames_top_of_upTo (d : LeafData) (hst : GenStanding d)
    (hC : StageConclusions d.pd.pr d.pd.th (Readout.stageSetup d.pd d.j)
      ((recordOf d).runData d.pd d.j))
    (hidxB : Readout.stageIndex d.pd (Readout.tIn d.pd (d.j + 1)) = d.j + 1)
    (hCS : CloseStatements)
    (hSn : SchedFacts d.P d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (d.j + 1))
    (hprev : ReadoutFactsUpTo d.W d.P d.eps d.N1 d.k d.S (d.S.tIn (d.j + 1))) :
    HoldFrames d.W d.L d.P d.eps d.epsS d.N1 d.k (Protocol.readout d.W d.P d.N1 d.k) (d.j + 1) :=
  holdFrames_top d hst hC hidxB hCS hSn
    (StretchBelow.stretch_at_top d hst hC hidxB hCS hprev)
    (framesUpTo_of_loop d hst hprev.loop)

end StepHviiiTop
end StageAux
end Skeleton
end AffineCore
