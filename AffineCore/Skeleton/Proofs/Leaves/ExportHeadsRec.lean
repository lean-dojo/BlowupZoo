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
import AffineCore.Skeleton.Proofs.Leaves.ExportCoefficientBounds
import AffineCore.Skeleton.Proofs.Leaves.ExportJunctionRegularity
import AffineCore.Skeleton.Proofs.Leaves.ExportCoreVorticityLowerBound
import AffineCore.Skeleton.Proofs.Leaves.ExportStirringAngleSmooth
import AffineCore.Skeleton.Proofs.Leaves.ExportTimeline
import AffineCore.Skeleton.Proofs.Leaves.ExportCovectorAmplitudeBounds
import AffineCore.Skeleton.Proofs.Leaves.ExportVorticityScaleBounds
import AffineCore.Skeleton.Proofs.Leaves.ExportAngleBounds
import AffineCore.Skeleton.Proofs.Leaves.ExportFlowMapBounds
import AffineCore.Skeleton.Proofs.Leaves.ExportLoopEquations
import AffineCore.Skeleton.Proofs.Leaves.ExportHitsBeforeHorizon
import AffineCore.Skeleton.Proofs.Leaves.ExportLandingBounds
import AffineCore.Skeleton.Proofs.Leaves.ExportRampUpBounds

/-!
# The export heads of the box record

We prove `ExportHeadsRec`, that the box record `recordOf` has all thirteen export heads of
`Leaves.ExportHeads`, by listing the export leaves `LemSGenExport*Rec`.
-/

public section

namespace AffineCore.Leaves

/-- The box record `recordOf` has all export heads. -/
theorem ExportHeadsRec.proof : ExportHeadsRec :=
  ⟨ExportStirringAngleSmoothStatement.proof,
    (ExportCovectorAmplitudeBoundsStatement.proof
        Skeleton.StageAux.Stage1AtLeaf.firstLandingStatement
      Skeleton.StageAux.Stage1AtLeaf.firstKickChoiceStatement),
    ExportVorticityScaleBoundsStatement.proof,
    ExportAngleBoundsStatement.proof,
    ExportFlowMapBoundsStatement.proof,
    ExportLandingBoundsStatement.proof,
    ExportJunctionRegularityStatement.proof,
    ExportCoefficientBoundsStatement.proof,
    ExportCoreVorticityLowerBoundStatement.proof,
    ExportRampUpBoundsStatement.proof,
    ExportTimelineStatement.proof,
    ExportHitsBeforeHorizonStatement.proof,
    ExportLoopEquationsStatement.proof⟩

end AffineCore.Leaves
