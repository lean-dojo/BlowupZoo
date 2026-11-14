/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.SlotsRec
import AffineCore.Skeleton.Framework.StageAux.TrackLettersAssembly
import AffineCore.Skeleton.Framework.StageAux.RaBlendSharpSize

/-!
# The tracking letters of the blend

We prove `TrackLettersRec`: at every generic stage the growth and blend constants satisfy the
tracking inequalities `TrackLetters`. The old amplitude tolerance is below `1`, the tilt band of the
blend lies in `(0, π/2)`, the lower blend coefficient is positive, the seed lies below the lower top
amplitude times the target, the slope ratios `usLo / u*` and `usHi / u*` lie in `[rLoR, rHiR]` with
the margin `kLogCoef εs`, and the rate of the amplitude coefficient is bounded (`raBlendSharp_le`).
-/

public section

namespace AffineCore.Leaves

open Skeleton.StageAux in
/-- At every generic stage the box constants satisfy `TrackLetters`. -/
theorem TrackLettersRec.proof : TrackLettersRec := fun d hst ↦
  TrackLettersAssembly.trackLetters_of_raBound d hst (RaBlendSharpSize.raBlendSharp_le d hst)
    (TrackLettersAssembly.dom_of_letters d hst)

end AffineCore.Leaves
