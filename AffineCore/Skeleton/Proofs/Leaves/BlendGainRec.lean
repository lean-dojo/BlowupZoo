/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.BlendSlots
import AffineCore.Skeleton.Framework.StageAux.BlendGain

/-!
# The gain of the blend for a generic stage

We prove the leaf `BlendGainRec`. For a generic stage in standing, take the blend run that starts at
the end state of growth, stays in its recovered blend boxes on `[t_a, t₁]`, starts with the
amplitude at its target and the slope within `1 ± kLogCoef εs` of the growing mode `u*`. Then the
log gain of the amplitude over the blend lies in `[1 - kBlendGain εs, 1 + kBlendGain εs]`.
`BlendGain.gain_of_recovered` proves it.
-/

public section

namespace AffineCore.Leaves

open AffineCore.Skeleton.StageAux in
/-- Along a recovered blend run of a generic stage, the log gain of the top amplitude from `t_a` to
`t₁` is within `kBlendGain εs` of one. -/
theorem BlendGainRec.proof : BlendGainRec :=
  fun d hst hsol hpre0 hpre hGs hhit hSB hTL hXL ↦
    BlendGain.gain_of_recovered d hst hsol hpre0 hpre hGs hhit hSB hTL hXL

end AffineCore.Leaves
