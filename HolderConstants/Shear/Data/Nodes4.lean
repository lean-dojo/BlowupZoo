/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Rat.Init

/-!
# The chain of segments of `u_y`, rows 1030 to 1369 of 1369

The rows `(t_m, U_m, M_m)`, `1030 ≤ m ≤ 1369`, of the chain of the constant `C₂(τ)` of the estimate
of `u_y` (Part I, Lemma 3.4) after its first row: the heights `t_m` are the walk of PDEAtlas's
`shearHolderNext` from `(2^-10)²` to `(2^15)²`, one slab a row; `U_m` is `U_0` plus four times the
slab costs `shearSlabCost` below `t_m`, `M_m` is `117/(2^15)²` plus the slab masses
`shearSlabMass` above `t_m`, in units of `2^-64`. The values were computed by Lean's interpreter;
the kernel checks every row in `HolderConstants.Shear.Steps`.
-/

@[expose] public section

namespace HolderConstants

set_option maxRecDepth 100000 in
/-- The rows `(t_m, U_m, M_m)`, `1030 ≤ m ≤ 1369`, of the chain of segments of `u_y`. -/
def shearNodes₄ : List (ℚ × ℚ × ℚ) :=
  json_data% (include_str "Nodes4.json") "shearNodes₄"

end HolderConstants
