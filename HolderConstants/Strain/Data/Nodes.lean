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
# The chain of slabs of `C₁`: heights and partial sums

The rows `(z_m, S_m)`, `1 ≤ m ≤ 362`, of the chain of slabs of the strain constant `C₁` after its
first row `(2^-17, 0)`: `S_m` is the sum of the values of PDEAtlas's slab check `strainSlab` on
the slabs `(z_k, z_(k+1)]`, `k < m`, in units of `2^-64`. The heights are the walk of
`strainSlabHeightNext` from `2^-17` to the first end of the authors' table of `C₁`, then 230 ends of
windows of the table, chosen so that each window keeps a reserve of `0.0005` below its value, then
the walk of `strainSlabHeightNext` to `2^30`. The values were computed by Lean's interpreter; the
kernel checks every row in `HolderConstants.Strain.Steps`.
-/

@[expose] public section

namespace HolderConstants

/-- The value of PDEAtlas's bottom check `strainBottomSlab`, in units of `2^-64`. -/
def strainBottomValue : ℤ :=
  json_data% (include_str "Nodes.json") "strainBottomValue"

set_option maxRecDepth 100000 in
/-- The rows `(z_m, S_m)`, `m ≥ 1`, of the chain of slabs of `C₁`. -/
def strainNodes : List (ℚ × ℤ) :=
  json_data% (include_str "Nodes.json") "strainNodes"

end HolderConstants
