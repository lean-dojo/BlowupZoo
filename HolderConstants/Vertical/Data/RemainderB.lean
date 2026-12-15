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
# The stored nodes of the walk of the remainder of `C₃(τ)`, piece 2 of 2

The nodes of the walk of the remainder of `C₃(τ)`: PDEAtlas's cells `shearRemainderCell` of the mesh
`shearNextRow verticalRemainderRatio` from `0` to `1 - δ`, `δ = (2^-15)²`, with the partial sums of
PDEAtlas's bounds of its cells, in units of `2^-64`. The values were computed by Lean's interpreter;
the kernel checks every step in `HolderConstants.Vertical.Steps`.
-/

@[expose] public section

namespace HolderConstants

set_option maxRecDepth 100000 in
/-- The stored nodes `(w, S)` of the walk of the remainder of `C₃(τ)`: PDEAtlas's cells
`shearRemainderCell` of the mesh `shearNextRow verticalRemainderRatio` from `0` to `1 - δ`,
`δ = (2^-15)²`, piece 2 of 2: the nodes and the partial sums of the cell bounds, in units of
`2^-64`. -/
def verticalRemainderB : List (ℚ × ℤ) :=
  json_data% (include_str "RemainderB.json") "verticalRemainderB"

/-- The value of the walk of the remainder of `C₃(τ)`, the bound of `∫_0^{1-δ} G` of the remainder
density `G`, the last partial sum of its nodes, in units of `2^-64`. -/
def verticalRemainderSum : ℤ :=
  json_data% (include_str "RemainderB.json") "verticalRemainderSum"

end HolderConstants
