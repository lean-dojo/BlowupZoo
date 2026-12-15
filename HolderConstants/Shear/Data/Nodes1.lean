/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Rat.Init

/-!
# The chain of segments of `u_y`, rows 1 to 343 of 1369

The rows `(t_m, U_m, M_m)`, `1 ≤ m ≤ 343`, of the chain of the constant `C₂(τ)` of the estimate
of `u_y` (Part I, Lemma 3.4) after its first row: the heights `t_m` are the walk of PDEAtlas's
`shearHolderNext` from `(2^-10)²` to `(2^15)²`, one slab a row; `U_m` is `U_0` plus four times the
slab costs `shearSlabCost` below `t_m`, `M_m` is `117/(2^15)²` plus the slab masses
`shearSlabMass` above `t_m`, in units of `2^-64`. The values were computed by Lean's interpreter;
the kernel checks every row in `HolderConstants.Shear.Steps`.
-/

@[expose] public section

namespace HolderConstants

/-- The first row `(a, U_0, M_0)` of the chain of `u_y`: the height `a = (2^-10)²`, the bound
`U_0 = 6 · 3.141593 · 2^-10` of `U(a)` and the bound `M_0` of `W(a)`. -/
def shearHead : ℚ × ℚ × ℚ :=
  json_data% (include_str "Nodes1.json") "shearHead"

set_option maxRecDepth 100000 in
/-- The rows `(t_m, U_m, M_m)`, `1 ≤ m ≤ 343`, of the chain of segments of `u_y`. -/
def shearNodes₁ : List (ℚ × ℚ × ℚ) :=
  json_data% (include_str "Nodes1.json") "shearNodes₁"

end HolderConstants
