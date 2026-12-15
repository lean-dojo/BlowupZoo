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
# The stored nodes of the outer walk of `C₃(τ)`

The nodes of the outer walk of `C₃(τ)`: PDEAtlas's slabs `shearSlabRight shearCellRatio` of the mesh
`shearNextHeight shearCellRatio` from `a = (2^-15)²` to `R = (2^20)²`, with the partial sums of
PDEAtlas's bounds of its cells, in units of `2^-64`. The values were computed by Lean's interpreter;
the kernel checks every step in `HolderConstants.Vertical.Steps`.
-/

@[expose] public section

namespace HolderConstants

set_option maxRecDepth 100000 in
/-- The stored nodes `(w, S)` of the outer walk of `C₃(τ)`: PDEAtlas's slabs
`shearSlabRight shearCellRatio` of the mesh `shearNextHeight shearCellRatio` from `a = (2^-15)²` to
`R = (2^20)²`: the nodes and the partial sums of the cell bounds, in units of `2^-64`. -/
def verticalOuter : List (ℚ × ℤ) :=
  json_data% (include_str "Outer.json") "verticalOuter"

/-- The value of the outer walk of `C₃(τ)`, the bound of `∫_a^R ∫_{p>1} shearColumnDensity p t`, the
last partial sum of its nodes, in units of `2^-64`. -/
def verticalOuterSum : ℤ :=
  json_data% (include_str "Outer.json") "verticalOuterSum"

end HolderConstants
