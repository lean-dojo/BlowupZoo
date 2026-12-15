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
# The entry of the authors' table of `C_y` for `b = ∞`

The entry `y_∞` of the table of `(τ/2) C₁(b) + C₂(b)` of the vertical Hölder estimate of `u_x` of
Chen and Hou for `b = ∞`, a binary64 number as an exact rational, with the partial sum of the last
row of `strainChain`.
-/

@[expose] public section

namespace HolderConstants

/-- The entry `y_∞` of the authors' table of `C_y` for `b = ∞`, with the sum `S` of the last row
of `strainChain`. -/
def crossWindowInf : ℚ × ℤ :=
  json_data% (include_str "Top.json") "crossWindowInf"

end HolderConstants
