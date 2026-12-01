/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05Export

/-!
# The export leaves for the box record of the construction

The export leaves of `R05Export` specialised to the box record `recordOf`.
-/

public section

namespace AffineCore
namespace Leaves

/-- The leaf `GenExportStirringAngleSmooth` for `recordOf`. -/
@[expose] def ExportStirringAngleSmoothStatement : Prop := GenExportStirringAngleSmooth recordOf

/-- The leaf `GenExportCovectorAmplitudeBounds` for `recordOf`. -/
@[expose] def ExportCovectorAmplitudeBoundsStatement : Prop :=
    GenExportCovectorAmplitudeBounds recordOf

/-- The leaf `GenExportVorticityScaleBounds` for `recordOf`. -/
@[expose] def ExportVorticityScaleBoundsStatement : Prop := GenExportVorticityScaleBounds recordOf

/-- The leaf `GenExportAngleBounds` for `recordOf`. -/
@[expose] def ExportAngleBoundsStatement : Prop := GenExportAngleBounds recordOf

/-- The leaf `GenExportFlowMapBounds` for `recordOf`. -/
@[expose] def ExportFlowMapBoundsStatement : Prop := GenExportFlowMapBounds recordOf

/-- The leaf `GenExportLandingBounds` for `recordOf`. -/
@[expose] def ExportLandingBoundsStatement : Prop := GenExportLandingBounds recordOf

/-- The leaf `GenExportJunctionRegularity` for `recordOf`. -/
@[expose] def ExportJunctionRegularityStatement : Prop := GenExportJunctionRegularity recordOf

/-- The leaf `GenExportCoefficientBounds` for `recordOf`. -/
@[expose] def ExportCoefficientBoundsStatement : Prop := GenExportCoefficientBounds recordOf

/-- The leaf `GenExportCoreVorticityLowerBound` for `recordOf`. -/
@[expose] def ExportCoreVorticityLowerBoundStatement : Prop :=
    GenExportCoreVorticityLowerBound recordOf

/-- The leaf `GenExportRampUpBounds` for `recordOf`. -/
@[expose] def ExportRampUpBoundsStatement : Prop := GenExportRampUpBounds recordOf

/-- The leaf `GenExportTimeline` for `recordOf`. -/
@[expose] def ExportTimelineStatement : Prop := GenExportTimeline recordOf

/-- The leaf `GenExportHitsBeforeHorizon` for `recordOf`. -/
@[expose] def ExportHitsBeforeHorizonStatement : Prop := GenExportHitsBeforeHorizon recordOf

/-- The leaf `GenExportLoopEquations` for `recordOf`. -/
@[expose] def ExportLoopEquationsStatement : Prop := GenExportLoopEquations recordOf

end Leaves
end AffineCore
