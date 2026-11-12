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
# The eigen ratio window of the growth phase

We prove `GexpEigenRec`: along a generic growth run, the ratio of `N / σ` to the growing slope
`u* = √(b/a)` of the top layer stays within `1 ± K εs` for every `K` with
`10 kGrowthDrift + 4 (kEpsA + kGrowthDrift + 2 K_og) ≤ K` and `K εs ≤ 1/2`. It follows from the
window of `calG`.
-/

public section

open Set

namespace AffineCore.Leaves

open Skeleton.StageAux in
/-- Along every generic growth run, `(N/σ) / u*` lies in `[1 - K εs, 1 + K εs]` for every admissible
`K`. Derived from `GexpWindowRec`. -/
theorem GexpEigenRec.proof (hW : GexpWindowRec) : GexpEigenRec := by
  intro d c x hst hA K hK hKε
  have hεs : 0 < d.epsS := hst.hεs
  have hkGD : 0 < d.L.kGrowthDrift := hst.hL.kGrowthDrift_pos
  have hKA : 0 < d.L.kEpsA := hst.hL.kEpsA_pos
  have hog : 0 < GExpansion.K_og d.W := by
    unfold GExpansion.K_og; linarith [hst.hW.Cvth_gt]
  have hKg0 : 0 ≤ d.L.kEpsA + d.L.kGrowthDrift + 2 * GExpansion.K_og d.W := by positivity
  have hwin := hW d c x hst hA (by nlinarith)
  exact GExpansion.eigenRatioAlong_of_le d hst hA hwin (GExpansion.i3_of_along d hst hA) hKg0
    hkGD.le (by linarith) hKε

end AffineCore.Leaves
