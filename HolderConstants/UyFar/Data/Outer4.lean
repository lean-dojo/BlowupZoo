/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Rat.Init

/-!
# The stored nodes of the outer walk from `m4` of `C₄(τ)`

The nodes of the outer walk from `m4` of `C₄(τ)`: the slabs
`shearSlabFrom shearCellRatio uyFarNode4` of the mesh `shearNextHeight shearCellRatio` from
`uyFarBottom4` to `R = (2^20)²`, with the partial sums of the bounds of its slabs, in units of
`2^-64`. The values were computed by Lean's interpreter; the kernel checks every step in
`HolderConstants.UyFar.Steps`.
-/

@[expose] public section

namespace HolderConstants

set_option maxRecDepth 100000 in
/-- The stored nodes `(w, S)` of the outer walk from `m4` of `C₄(τ)`: the slabs
`shearSlabFrom shearCellRatio uyFarNode4` of the mesh `shearNextHeight shearCellRatio` from
`uyFarBottom4` to `R = (2^20)²`: the nodes and the partial sums of the slab bounds, in units of
`2^-64`. -/
def uyFarOuter4 : List (ℚ × ℤ) :=
  json_data% (include_str "Outer4.json") "uyFarOuter4"

/-- The value of the outer walk from `m4` of `C₄(τ)`, the bound of
`∫_a^R ∫_{p>m4} shearColumnDensity p t`, the last partial sum of its nodes, in units of `2^-64`. -/
def uyFarOuter4Sum : ℤ :=
  json_data% (include_str "Outer4.json") "uyFarOuter4Sum"

end HolderConstants
