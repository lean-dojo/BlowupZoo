/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 28 to 31 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 28`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 28`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_028 :
    supRowCheck (supPos 28) 1 (supThr 28) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 29`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 29`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_029 :
    supRowCheck (supPos 29) 1 (supThr 29) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 30`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 30`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_030 :
    supRowCheck (supPos 30) 1 (supThr 30) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 31`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 31`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_031 :
    supRowCheck (supPos 31) 1 (supThr 31) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
