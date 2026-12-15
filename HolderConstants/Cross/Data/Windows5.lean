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
# The authors' table of `C_y` of `u_x`, windows 2601 to 3250 of 3895

The windows `(a_(j+1), y_j)`, `2601 ≤ j ≤ 3250`, of the table of the constant
`(τ/2) C₁(b) + C₂(b)` of the vertical Hölder estimate of `u_x` of Chen and Hou (Part I,
Lemma 3.3), with the partial sum `S` of the row of `strainChain` at which the window reads `C₁`:
the table claims `(τ/2) C₁(b) + C₂(b) ≤ y_j` on the window `[a_j, a_(j+1)]`, so for every
`b ≤ a_(j+1)`. The ends and the values are the binary64 numbers of the stored table, as exact
rationals.
-/

@[expose] public section

namespace HolderConstants

set_option maxRecDepth 100000 in
/-- The windows `(a_(j+1), (y_j, S))`, `2601 ≤ j ≤ 3250`, of the authors' table of `C_y`, with the
sum `S` of `strainChain` at `a_(j+1)`. -/
def crossWindows₅ : List (ℚ × (ℚ × ℤ)) :=
  json_data% (include_str "Windows5.json") "crossWindows₅"

end HolderConstants
