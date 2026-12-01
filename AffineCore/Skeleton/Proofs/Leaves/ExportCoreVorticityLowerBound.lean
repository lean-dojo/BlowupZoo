/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05ExportRec
import AffineCore.Skeleton.Framework.StageAux.GenUpToWw
import AffineCore.Skeleton.Framework.StageAux.CloseInstancesB

/-!
# Exporting the core vorticity at landing

We prove `ExportCoreVorticityLowerBoundStatement`, the export leaf that gives the lower bounds of
Lemma S on the core vorticity at each landing (`CoreVorticityLowerBoundUpTo`) up to the landing time
of stage `j + 1`.
-/

public section

namespace AffineCore.Leaves

/-- After a generic stage has run, the core vorticity bounds of Lemma S hold up to its landing
time. -/
theorem ExportCoreVorticityLowerBoundStatement.proof : ExportCoreVorticityLowerBoundStatement :=
  fun d hst hCS hC hT _hSch hidxB hF ↦
    Skeleton.StageAux.GenUpToWw.W_continue_of_witness d.W d.L d.P d.eps d.epsS d.N1 d.k d.C
      hst.hH hT.times_new hst.hεs.le hst.hsmall
      (Skeleton.StageAux.CloseInstancesB.upperAt_top d hst hC hidxB hCS).witness
      hF.witness

end AffineCore.Leaves
