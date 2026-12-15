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
# The authors' table of `C₁`, windows 2923 to 3895 of 3895

The windows `(a_(j+1), t_j)`, `2923 ≤ j ≤ 3895`, of the table of the strain constant `C₁(b)` of Chen
and Hou (Part I, Lemma 3.1; Part II, §4.3.3 reads the window values): the table claims
`C₁(b) ≤ t_j` on the window `[a_j, a_(j+1)]`, so for every `b ≤ a_(j+1)`, since `C₁` is
nondecreasing. The ends and the values are the binary64 numbers of the stored table, as exact
rationals.
-/

@[expose] public section

namespace HolderConstants

set_option maxRecDepth 100000 in
/-- The windows `(a_(j+1), t_j)`, `2923 ≤ j ≤ 3895`, of the authors' table of `C₁`. -/
def strainWindows₄ : List (ℚ × ℚ) :=
  json_data% (include_str "Windows4.json") "strainWindows₄"

/-- The entry of the authors' table of `C₁` for `b = ∞`, a binary64 number as an exact
rational. -/
def strainWindowInf : ℚ :=
  json_data% (include_str "Windows4.json") "strainWindowInf"

end HolderConstants
