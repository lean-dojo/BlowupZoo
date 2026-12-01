/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.R05ExportRec
import AffineCore.Skeleton.Framework.StageAux.GenUpToE

/-!
# Exporting clause (e) of Lemma S

We prove `ExportAngleBoundsStatement`, the export leaf that gives clause (e) of Lemma S up to the
landing time of stage `j + 1`: the relative tilts and angles of the layers, the bounds on `ψ` and
`ψ'`, and the bounds on `calG` and `ρ`.
-/

public section

namespace AffineCore.Leaves

open Skeleton.StageAux in
/-- After a generic stage has run, clause (e) of Lemma S holds up to its landing time. -/
theorem ExportAngleBoundsStatement.proof : ExportAngleBoundsStatement :=
  GenUpToE.e_rec

end AffineCore.Leaves
