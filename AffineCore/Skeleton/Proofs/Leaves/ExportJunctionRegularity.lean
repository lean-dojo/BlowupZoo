/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05ExportRec
import AffineCore.Skeleton.Framework.StageAux.GenUpToJRec

/-!
# Exporting the junction regularity

We prove `ExportJunctionRegularityStatement`, the export leaf that gives the regularity at the
junctions of Lemma S (`JunctionRegularityUpTo`) up to the landing time of stage `j + 1`, from clause
(c) up to that time.
-/

public section

namespace AffineCore.Leaves

/-- After a generic stage has run and clause (c) holds up to its landing time, the junction
regularity of Lemma S holds up to that time. -/
theorem ExportJunctionRegularityStatement.proof : ExportJunctionRegularityStatement :=
  Skeleton.StageAux.GenUpToJRec.export_J

end AffineCore.Leaves
