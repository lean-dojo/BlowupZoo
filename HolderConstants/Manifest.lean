/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import HolderConstants.Strain.Chain
import HolderConstants.Strain.Data.Manifest
import HolderConstants.Cross.Chain
import HolderConstants.Cross.Data.Manifest
import HolderConstants.Cross.Data.Top

/-!
# The window lists against the manifests of the authors' tables

The window theorems `strainConstant_le_of_mem_strainWindows` and
`strainConstant_add_le_of_mem_crossWindows` hold for every window of the lists `strainWindows`
and `crossWindows`. The kernel checks here that these lists are the authors' tables of `C₁` and
`C_y`: their length, first and last window, sum of the ends, and sum of the values with the entry
`b = ∞` are the numbers that a script read from the stored tables
(`HolderConstants.Strain.Data.Manifest`, `HolderConstants.Cross.Data.Manifest`; the two tables
have the same ends). So a window lost or changed in the lists breaks the build.

## Main results

* `strainWindows_manifest`: `strainWindows` and `strainWindowInf` agree with the manifest of the
  table of `C₁`.
* `crossWindows_manifest`: the windows `(a_(j+1), y_j)` of `crossWindows` and the value of
  `crossWindowInf` agree with the manifest of the table of `C_y`.
-/

namespace HolderConstants

set_option maxRecDepth 100000 in
/-- The list `strainWindows` has the count, the first and the last window and the sum of the ends
of the authors' table of `C₁`, and its values with the entry `b = ∞` (`strainWindowInf`) the sum
of the values of the table. -/
theorem strainWindows_manifest : strainWindows.length = tableWindowCount ∧
    strainWindows.head? = some strainWindowFirst ∧
    strainWindows.getLast? = some strainWindowLast ∧
    (strainWindows.map Prod.fst).sum = tableEndSum ∧
    (strainWindows.map Prod.snd).sum + strainWindowInf = strainValueSum := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The windows `(a_(j+1), y_j)` of `crossWindows` have the count, the first and the last window
and the sum of the ends of the authors' table of `C_y`, and their values with the entry `b = ∞`
(the value of `crossWindowInf`) the sum of the values of the table. -/
theorem crossWindows_manifest : crossWindows.length = tableWindowCount ∧
    (crossWindows.map fun w ↦ (w.1, w.2.1)).head? = some crossWindowFirst ∧
    (crossWindows.map fun w ↦ (w.1, w.2.1)).getLast? = some crossWindowLast ∧
    (crossWindows.map Prod.fst).sum = tableEndSum ∧
    (crossWindows.map fun w ↦ w.2.1).sum + crossWindowInf.1 = crossValueSum := by
  decide +kernel

end HolderConstants
