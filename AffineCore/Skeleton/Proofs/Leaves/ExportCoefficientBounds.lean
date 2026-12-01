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
# Exporting the coefficient bounds

We prove `ExportCoefficientBoundsStatement`, the export leaf that gives the coefficient bounds of
Lemma S (`CoefficientBoundsUpTo`) up to the landing time `t_b` of stage `j + 1`.
-/

public section

namespace AffineCore.Leaves

open Skeleton.StageAux in
/-- After a generic stage has run, the coefficient bounds of Lemma S hold up to its landing time. -/
theorem ExportCoefficientBoundsStatement.proof : ExportCoefficientBoundsStatement := by
  intro d hst hCS hC hT _ hIdx hprev
  exact GenContinueRec.continue_H4_rec d hst hCS hC hT hIdx hprev.H4

end AffineCore.Leaves
