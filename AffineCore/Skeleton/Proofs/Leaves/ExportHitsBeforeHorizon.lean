/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05ExportRec
import AffineCore.Skeleton.Framework.StageAux.UpToGlue

/-!
# Exporting the absence of failed steps

We prove `ExportHitsBeforeHorizonStatement`, the export leaf that gives `HitsBeforeHorizonUpTo`, the
hit of every growth target in time, up to the landing time of stage `j + 1`.
-/

public section

open Set

namespace AffineCore.Leaves

open StageAnalysis Skeleton.StageAux

/-- After a generic stage has run, no growth step up to its landing time fails. -/
theorem ExportHitsBeforeHorizonStatement.proof : ExportHitsBeforeHorizonStatement := by
  intro d hst _ _ hT _ _ hF
  have hj := hst.one_le
  obtain ⟨h1, h2⟩ := hF.nodefault
  have hPB1 : ∀ {n : ℕ}, PlantedBefore d.S (d.S.tB (d.j + 1)) n ↔ n ≤ d.j + 1 := fun {n} ↦
    UpToGlue.plantedBefore_tB_iff_of_hypH hst.hH hT.times_new
  have hPB0 : ∀ {n : ℕ}, PlantedBefore d.S (d.S.tIn (d.j + 1)) n ↔ n < d.j + 1 := fun {n} ↦
    UpToGlue.plantedBefore_tIn_iff_of_hypH hst.hH
  refine ⟨fun _ ↦ h1 (hPB0.mpr (by omega)), fun m hm hPB ↦ ?_⟩
  rcases Nat.lt_or_ge m (d.j + 1) with hlt | hge
  · exact h2 m hm (hPB0.mpr hlt)
  · have em : m = d.j + 1 := le_antisymm (hPB1.mp hPB) hge
    subst em
    obtain ⟨_, hOne, hB, -⟩ := hT.times_new
    have hlen := hT.stage_len_new
    have eCS : d.C.lenStage = d.W.CS := by rw [hst.hCdef]; rfl
    rw [eCS] at hlen
    linarith

end AffineCore.Leaves
