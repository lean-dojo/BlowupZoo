/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Framework.StageAux.RateSharpLineA
import AffineCore.Skeleton.Framework.StageAux.RateSharpLineB

/-!
# The sharp rate lines in standing

`rateSharpLines_of_standing` collects the two halves `line_a_of_standing` and `line_b_of_standing`
into the sharp rate lines `BlendParentSharp.RateSharpLines` of the layer below the newest, at every
stage `j ≥ 2` in standing.
-/

public section

noncomputable section

namespace AffineCore.Skeleton.StageAux.RateSharpSched

/-- In standing at a stage `j ≥ 2`, the sharp rate lines of the blend hold. -/
theorem rateSharpLines_of_standing (d : Leaves.LeafData) (hst : Leaves.GenStanding d)
    (hj2 : 2 ≤ d.j) : BlendParentSharp.RateSharpLines d :=
  ⟨line_a_of_standing d hst hj2, line_b_of_standing d hst hj2⟩

end AffineCore.Skeleton.StageAux.RateSharpSched
