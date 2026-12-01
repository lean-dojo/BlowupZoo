/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05ExportRec
import AffineCore.Skeleton.Framework.StageAux.GenContinueRec

/-!
# Exporting the per-stage clauses

We prove `ExportLandingBoundsStatement`, the export leaf that gives the per-stage clauses
`LandingBoundsUpTo` (steer bounds, kick and log gain ranges, landing of the new layer) up to the
landing time of stage `j + 1`.
-/

public section

namespace AffineCore.Leaves

open Skeleton.StageAux in
/-- After a generic stage has run, the per-stage clauses of Lemma S hold up to its landing time. -/
theorem ExportLandingBoundsStatement.proof : ExportLandingBoundsStatement := by
  intro d hst hCS hC hT _ hIdx hprev
  exact GenContinueRec.continue_plus_rec d hst hCS hC hT hIdx hprev.plus

end AffineCore.Leaves
