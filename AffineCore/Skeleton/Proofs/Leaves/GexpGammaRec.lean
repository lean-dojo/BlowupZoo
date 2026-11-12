/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.GExpansionGamma

/-!
# The rate window of the growth phase

We prove `GexpGammaRec`: along a generic growth run, the growth rate `√(ab)` of the top layer stays
within `1 ± K εs` of `σ sin s`, the rate `Γ` of the stage, with
`K = kEpsA + kGrowthDrift + 2 K_og + 2 kGrowthDrift` and `K εs ≤ 1/2`. It combines items I1, I2 and
I3.
-/

public section

namespace AffineCore.Leaves

open Skeleton.StageAux

/-- Along every generic growth run, `√(ab)` lies within `(1 ± K εs) σ sin s` for the constant `K`
built from `kEpsA`, `kGrowthDrift` and `K_og`, when `K εs ≤ 1/2`. Derived from items I1, I2 and
I3. -/
theorem GexpGammaRec.proof (h1 : GexpI1Rec) (h2 : GexpI2Rec) (h3 : GexpI3Rec) :
    GexpGammaRec := by
  intro d c x hst hA hsm
  have hGD : 0 ≤ d.L.kGrowthDrift := hst.hL.kGrowthDrift_pos.le
  have hε : 0 ≤ d.epsS := hst.hεs.le
  refine GExpansionGamma.gammaWindowAlong_of_le d hst c x ?_ hA (h1 d c x hst hA) (h2 d c x hst hA)
    (h3 d c x hst hA) ?_
  · linarith
  · nlinarith

end AffineCore.Leaves
