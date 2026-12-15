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
# The chain of blocks of `C₂`, rows 2027 to 3039 of 4052

The rows `(p_m, S_m)`, `2027 ≤ m ≤ 3039`, of the chain of blocks of the constant `C₂` after its
first row `((2^-16)², 0)`: `S_m` is the sum of the values of PDEAtlas's cell walk `crossBlock` by
the rule `crossNext` on the blocks `(p_k, p_(k+1)]`, `k < m`, in units of `2^-64`. The ends are
the squares `p = e_j²` of `e_j = (⌊√(a_(j+1) 4^30)⌋ + 1)/2^30` for the ends `a_(j+1)` of the
windows of the authors' table of `C_y`, a row every 400 cells between them, and `(2^16)²`. The
values were computed by Lean's interpreter; the kernel checks every row in
`HolderConstants.Cross.Steps`.
-/

@[expose] public section

namespace HolderConstants

set_option maxRecDepth 100000 in
/-- The rows `(p_m, S_m)`, `2027 ≤ m ≤ 3039`, of the chain of blocks of `C₂`. -/
def crossNodes₃ : List (ℚ × ℤ) :=
  json_data% (include_str "Nodes3.json") "crossNodes₃"

end HolderConstants
