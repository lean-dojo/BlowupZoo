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
# The stored nodes of the walk of rows of `C₃(τ)`

The nodes of the walk of rows of `C₃(τ)`: PDEAtlas's row slabs `shearRowSlab verticalRowRatio` of
the mesh `shearNextHeight shearCellRatio` from `b = (2^-15)²` to `0.5774`, with the partial sums of
PDEAtlas's bounds of its cells, in units of `2^-64`. The values were computed by Lean's interpreter;
the kernel checks every step in `HolderConstants.Vertical.Steps`.
-/

@[expose] public section

namespace HolderConstants

set_option maxRecDepth 100000 in
/-- The stored nodes `(w, S)` of the walk of rows of `C₃(τ)`: PDEAtlas's row slabs
`shearRowSlab verticalRowRatio` of the mesh `shearNextHeight shearCellRatio` from `b = (2^-15)²` to
`0.5774`: the nodes and the partial sums of the cell bounds, in units of `2^-64`. -/
def verticalRows : List (ℚ × ℤ) :=
  json_data% (include_str "Rows.json") "verticalRows"

/-- The value of the walk of rows of `C₃(τ)`, the bound of `∫_b^{0.5774} ∫ shearRowDensity p q`, the
last partial sum of its nodes, in units of `2^-64`. -/
def verticalRowsSum : ℤ :=
  json_data% (include_str "Rows.json") "verticalRowsSum"

end HolderConstants
