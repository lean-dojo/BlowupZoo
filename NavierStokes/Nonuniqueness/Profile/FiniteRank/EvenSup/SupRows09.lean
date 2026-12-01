/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 36 to 39 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 36`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 36`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_036 :
    supRowCheck (supPos 36) 1 (supThr 36) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 37`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 37`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_037 :
    supRowCheck (supPos 37) 1 (supThr 37) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 38`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 38`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_038 :
    supRowCheck (supPos 38) 1 (supThr 38) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 39`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 39`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_039 :
    supRowCheck (supPos 39) 1 (supThr 39) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
