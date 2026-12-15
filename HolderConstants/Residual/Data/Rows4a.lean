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
# The chain 4 of `v_x`, rows 1 to 319 of 955

The rows `(t_m, U_m, M_m, D_m)`, `1 ≤ m ≤ 319`, of the chain 4 of the constant `C₁(τ)` of the
estimate of `v_x` (Part I, Lemma 3.4), for `B > 10`, after its first row: the heights `t_m` are the
walk of PDEAtlas's mesh `shearResidualNext (1/128)` from `(2^-10)²` to `(2^15)²`, one slab a row;
`U_m` is `U_0` plus four times the slab costs `shearSlabCost` below `t_m`, `M_m` the slab masses
`shearSlabMass` above `t_m` plus `117/(2^15)²`, and `D_m` the lower bound of the line defect at
`t_m` in units of `2^-64`, `0` where the check of the slab needs none. The values were computed by
Lean's interpreter; the kernel checks every row in `HolderConstants.Residual.Steps`.
-/

@[expose] public section

namespace HolderConstants

/-- The first row `(a, U_0, M_0, D_0)` of the chain 4 of `v_x`: the height `a = (2^-10)²`, the
bound `U_0` of `U(a)`, the bound `M_0` of `W(a)` and the stored defect `D_0`. -/
def residualHead4 : ℚ × ℚ × ℚ × ℤ :=
  json_data% (include_str "Rows4a.json") "residualHead4"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
-- the elaboration of a few hundred rows of large rationals runs past the default
/-- The rows `(t_m, U_m, M_m, D_m)`, `1 ≤ m ≤ 319`, of the chain 4 of `v_x`. -/
def residualRows4a : List (ℚ × ℚ × ℚ × ℤ) :=
  json_data% (include_str "Rows4a.json") "residualRows4a"

end HolderConstants
