/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Rat.Init

/-!
# The manifest of the authors' table of `C_y`

Numbers read by a script from the authors' stored table of `C_y`
(`Est_hol_const_itl.mat`, `holc.y{2,2}`), as exact rationals of the stored binary64
numbers: the first and the last window `(a_(j+1), t_j)` and the sum of the values `t_j` with the
entry `b = ∞`; the count and the ends are those of the table of `C₁` (`tableWindowCount`,
`tableEndSum`).
`crossWindows_manifest` proves that the window list `crossWindows` has them,
so that a change of the list or of the table is seen.
-/

@[expose] public section

namespace HolderConstants

/-- The first window `(a_2, t_1)` of the authors' table of `C_y`. -/
def crossWindowFirst : ℚ × ℚ :=
  json_data% (include_str "Manifest.json") "crossWindowFirst"

/-- The last window with a finite right end of the authors' table of `C_y`. -/
def crossWindowLast : ℚ × ℚ :=
  json_data% (include_str "Manifest.json") "crossWindowLast"

/-- The sum of the values `t_j` of the authors' table of `C_y`, the entry `b = ∞` with them. -/
def crossValueSum : ℚ :=
  json_data% (include_str "Manifest.json") "crossValueSum"

end HolderConstants
