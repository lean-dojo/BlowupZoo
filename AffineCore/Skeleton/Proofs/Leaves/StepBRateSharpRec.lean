/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.StepBSlots
import AffineCore.Skeleton.Framework.StageAux.BlendRateSharp
import AffineCore.Skeleton.Framework.StageAux.RateSharpLines

/-!
# The sharp rate bounds of the blend for a generic stage

We prove the leaf `StepBRateSharpRec`. Along a recovered blend run of a generic stage with index
`j ≥ 2`, the time derivatives of the coefficients `a` and `b` of the newest layer are bounded in
absolute value by `kLogCoef` times the rate scale `frakSAt d.pd j` times `a` and `b`. The proof is
`BlendParentSharp.rateSharp_of_lines` with the lines of `RateSharpSched.rateSharpLines_of_standing`.
-/

public section

namespace AffineCore.Leaves

open AffineCore.Skeleton.StageAux in
/-- For every generic stage in standing, the logarithmic derivatives of `a` and `b` along the blend
are bounded by `kLogCoef` times the rate scale `frakSAt`. -/
theorem StepBRateSharpRec.proof : StepBRateSharpRec :=
  fun d hst ↦ BlendParentSharp.rateSharp_of_lines d hst
    (fun hj2 ↦ RateSharpSched.rateSharpLines_of_standing d hst hj2)

end AffineCore.Leaves
