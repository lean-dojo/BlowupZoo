/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 40 to 43 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 40`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 40`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_040 :
    supRowCheck (supPos 40) 1 (supThr 40) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 41`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 41`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_041 :
    supRowCheck (supPos 41) 1 (supThr 41) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 42`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 42`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_042 :
    supRowCheck (supPos 42) 1 (supThr 42) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 43`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 43`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_043 :
    supRowCheck (supPos 43) 1 (supThr 43) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
