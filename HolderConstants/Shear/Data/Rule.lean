/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Rat.Init

/-!
# The rule of the segments of `u_y`

The chain of segments of the constant `C₂(τ)` of the estimate of `u_y` walks PDEAtlas's slabs of
the mesh `shearHolderNext` from `a = (2^-10)²` to `R = (2^15)²`, one slab a segment. The ratio of
the cells in `p` of the slab costs, the number of slabs that a segment may walk (one, and the end)
and the roots of the ends `a` and `R`, where PDEAtlas bounds the envelope near `0` and near
infinity, are the data of the chain; the kernel checks every segment in
`HolderConstants.Shear.Steps`.
-/

@[expose] public section

namespace HolderConstants

/-- The ratio `1/16` of the cells in `p` of the slab costs `shearSlabCost` of `u_y`. -/
def shearCellRatio : ℚ :=
  json_data% (include_str "Rule.json") "shearCellRatio"

/-- The fuel of the walk of a segment of `u_y`: one slab and the end. -/
def shearFuel : ℕ :=
  json_data% (include_str "Rule.json") "shearFuel"

/-- The root `2^-10` of the first height `a = (2^-10)²` of the chain of `u_y`. -/
def shearHeadRoot : ℚ :=
  json_data% (include_str "Rule.json") "shearHeadRoot"

/-- The root `2^15` of the last height `R = (2^15)²` of the chain of `u_y`. -/
def shearTailRoot : ℚ :=
  json_data% (include_str "Rule.json") "shearTailRoot"

end HolderConstants
