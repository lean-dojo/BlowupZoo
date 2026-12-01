/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05CloseRec
import AffineCore.Skeleton.Framework.StageAux.CloseExtra
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesB

/-!
# The extra induction hypothesis of the next stage

We prove `CloseExtraStatement`, the close leaf that delivers `StageAnalysis.HypHExtra` for the next
stage, the part of the induction hypothesis of Lemma S not carried by the other close leaves.
-/

public section

open Set AffineCore.StageAnalysis

namespace AffineCore.Leaves

/-- At every generic stage in standing, under the close statements, with the facts of Lemma S up to
the start `tIn (j + 1)` of the stage, the stage conclusions, the time and schedule facts and the
stage index, the extra induction hypothesis holds at stage `j + 2`. -/
theorem CloseExtraStatement.proof : CloseExtraStatement := by
  intro d hst hS _ hC hT _ hidx
  have hj : 1 ≤ d.j := hst.one_le
  obtain ⟨h1, h2, h3, h4⟩ := hT.times_new
  have htBprev : d.S.tB (d.j + 1 - 1) = d.S.tIn (d.j + 1) := by
    rw [Nat.add_sub_cancel]
    exact (hst.hH.times d.j hj (Nat.lt_succ_self d.j)).2.2.2
  have hσ : 0 ≤ d.S.sigma (d.j + 1 - 1) := by
    rw [Nat.add_sub_cancel]
    exact (hst.hH.sigma_pos d.j (Nat.lt_succ_self d.j)).le
  have hU := Skeleton.StageAux.CloseInstancesB.upperAt_top d hst hC hidx hS
  exact Skeleton.StageAux.CloseExtra.hypH_extra_succ hst.hε.le hσ htBprev h4
    (h1.trans (h2.trans h3)).le hst.hExtra hU.holdOlderLayers hU.holdTails

end AffineCore.Leaves
