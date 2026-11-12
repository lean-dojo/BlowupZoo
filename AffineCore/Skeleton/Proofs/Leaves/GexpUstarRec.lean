/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Leaves.GExpansionRec
import AffineCore.Skeleton.Framework.StageAux.GExpansionUstar

/-!
# The slope window of the growth phase

We prove `GexpUstarRec`: along a generic growth run, the growing slope `u* = √(b/a)` of the top
layer stays within `1 ± K εs` of `N ‖ζ‖ / σ` for every `K` with
`kGrowthDrift + 2 (kEpsA + kGrowthDrift + 2 K_og) ≤ K` and `K εs ≤ 1/2`.
-/

public section

open Set

namespace AffineCore.Leaves

open Skeleton.StageAux in
/-- Along every generic growth run, `u*` lies within `(1 ± K εs) N ‖ζ‖ / σ` for every admissible
`K`. Derived from `GexpWindowRec`. -/
theorem GexpUstarRec.proof (hW : GexpWindowRec) : GexpUstarRec := by
  intro d c x hst hA K hK hKε
  have hεs : 0 < d.epsS := hst.hεs
  have hkGD : 0 < d.L.kGrowthDrift := hst.hL.kGrowthDrift_pos
  have hKA : 0 < d.L.kEpsA := hst.hL.kEpsA_pos
  have hog : 0 < GExpansion.K_og d.W := by
    unfold GExpansion.K_og; linarith [hst.hW.Cvth_gt]
  have hKg0 : 0 ≤ d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W := by positivity
  have hwin := hW d c x hst hA (by nlinarith)
  exact GExpansion.ustarWindowAlong_of_le d hst hA hwin (GExpansion.i3_of_along d hst hA) hKg0
    hkGD.le (by linarith) hKε

end AffineCore.Leaves
