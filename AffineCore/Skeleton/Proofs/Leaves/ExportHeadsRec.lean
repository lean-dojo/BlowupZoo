/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Skeleton.Framework.StageAux.Stage1AtLeaf

public import AffineCore.Skeleton.Leaves.R05Assembly
import AffineCore.Skeleton.Proofs.Leaves.LemSGenExportH4Rec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenExportJRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenExportWRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenExportARec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenExportBRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenExportCRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenExportDRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenExportERec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenExportFRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenExportLoopRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenExportNodefaultRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenExportPlusRec
import AffineCore.Skeleton.Proofs.Leaves.LemSGenExportRampRec

/-!
# The export heads of the box record

We prove `ExportHeadsRec`, that the box record `recordOf` has all thirteen export heads of
`Leaves.ExportHeads`, by listing the export leaves `LemSGenExport*Rec`.
-/

public section

namespace AffineCore.Leaves

/-- The box record `recordOf` has all export heads. -/
theorem ExportHeadsRec.proof : ExportHeadsRec :=
  ⟨LemSGenExportARec.proof,
    (LemSGenExportCRec.proof Skeleton.StageAux.Stage1AtLeaf.firstLandingStatement
      Skeleton.StageAux.Stage1AtLeaf.firstKickChoiceStatement),
    LemSGenExportDRec.proof,
    LemSGenExportERec.proof,
    LemSGenExportFRec.proof,
    LemSGenExportPlusRec.proof,
    LemSGenExportJRec.proof,
    LemSGenExportH4Rec.proof,
    LemSGenExportWRec.proof,
    LemSGenExportRampRec.proof,
    LemSGenExportBRec.proof,
    LemSGenExportNodefaultRec.proof,
    LemSGenExportLoopRec.proof⟩

end AffineCore.Leaves
