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

/-- The leaf `LemSGenExportA` for `recordOf`. -/
@[expose] def LemSGenExportARec : Prop := LemSGenExportA recordOf

/-- The leaf `LemSGenExportC` for `recordOf`. -/
@[expose] def LemSGenExportCRec : Prop := LemSGenExportC recordOf

/-- The leaf `LemSGenExportD` for `recordOf`. -/
@[expose] def LemSGenExportDRec : Prop := LemSGenExportD recordOf

/-- The leaf `LemSGenExportE` for `recordOf`. -/
@[expose] def LemSGenExportERec : Prop := LemSGenExportE recordOf

/-- The leaf `LemSGenExportF` for `recordOf`. -/
@[expose] def LemSGenExportFRec : Prop := LemSGenExportF recordOf

/-- The leaf `LemSGenExportPlus` for `recordOf`. -/
@[expose] def LemSGenExportPlusRec : Prop := LemSGenExportPlus recordOf

/-- The leaf `LemSGenExportJ` for `recordOf`. -/
@[expose] def LemSGenExportJRec : Prop := LemSGenExportJ recordOf

/-- The leaf `LemSGenExportH4` for `recordOf`. -/
@[expose] def LemSGenExportH4Rec : Prop := LemSGenExportH4 recordOf

/-- The leaf `LemSGenExportW` for `recordOf`. -/
@[expose] def LemSGenExportWRec : Prop := LemSGenExportW recordOf

/-- The leaf `LemSGenExportRamp` for `recordOf`. -/
@[expose] def LemSGenExportRampRec : Prop := LemSGenExportRamp recordOf

/-- The leaf `LemSGenExportB` for `recordOf`. -/
@[expose] def LemSGenExportBRec : Prop := LemSGenExportB recordOf

/-- The leaf `LemSGenExportNodefault` for `recordOf`. -/
@[expose] def LemSGenExportNodefaultRec : Prop := LemSGenExportNodefault recordOf

/-- The leaf `LemSGenExportLoop` for `recordOf`. -/
@[expose] def LemSGenExportLoopRec : Prop := LemSGenExportLoop recordOf

end Leaves
end AffineCore
