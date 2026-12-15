/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Rat.Init

/-!
# The entries near the axis of the lower table of `v_x`

The entries `(ℓ, u, v)` of the lower table of the constant `C₁(τ)` of the estimate of `v_x`
(Part I, Lemma 3.4) for the heights from `(2^-10)²` to `1/16`: the slabs `[ℓ, u]` are groups of
slabs of PDEAtlas's mesh `shearResidualNext (1/128)`, and `v = 6 · 3.141593 · √u` from above is
PDEAtlas's bound of the lower cost near the axis (`shearLowerTableBottomOk`). The values were
computed by Lean's interpreter; the kernel checks them in `HolderConstants.Residual.Lower`.
-/

@[expose] public section

namespace HolderConstants

set_option maxRecDepth 100000 in
/-- The entries `(ℓ, u, v)` near the axis of the lower table of `v_x`. -/
def residualBottom : List (ℚ × ℚ × ℚ) :=
  json_data% (include_str "Bottom.json") "residualBottom"

end HolderConstants
