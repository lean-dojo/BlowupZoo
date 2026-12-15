/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.Json

public import Mathlib.Data.Rat.Init

/-!
# The manifest of the authors' table of `C₁`

Numbers read by a script from the authors' stored table of `C₁`
(`Est_hol_const_itl.mat`, `holc.x{2,2}`), as exact rationals of the stored binary64
numbers: the count of the windows with a finite right end and the sum of their ends `a_(j+1)`,
which the table of `C_y` shares, the first and the last window `(a_(j+1), t_j)` and the
sum of the values `t_j` with the entry `b = ∞`.
`strainWindows_manifest` proves that the window list `strainWindows` has them,
so that a change of the list or of the table is seen.
-/

@[expose] public section

namespace HolderConstants

/-- The count of the windows with a finite right end of the authors' tables of `C₁` and
`C_y`. -/
def tableWindowCount : ℕ :=
  json_data% (include_str "Manifest.json") "tableWindowCount"

/-- The sum of the finite right ends `a_(j+1)` of the authors' tables of `C₁` and `C_y`. -/
def tableEndSum : ℚ :=
  json_data% (include_str "Manifest.json") "tableEndSum"

/-- The first window `(a_2, t_1)` of the authors' table of `C₁`. -/
def strainWindowFirst : ℚ × ℚ :=
  json_data% (include_str "Manifest.json") "strainWindowFirst"

/-- The last window with a finite right end of the authors' table of `C₁`. -/
def strainWindowLast : ℚ × ℚ :=
  json_data% (include_str "Manifest.json") "strainWindowLast"

/-- The sum of the values `t_j` of the authors' table of `C₁`, the entry `b = ∞` with them. -/
def strainValueSum : ℚ :=
  json_data% (include_str "Manifest.json") "strainValueSum"

end HolderConstants
