/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 112 to 115 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 112`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 112`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_112 :
    supRowCheck (supPos 112) 1 (supThr 112) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 113`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 113`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_113 :
    supRowCheck (supPos 113) 1 (supThr 113) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 114`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 114`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_114 :
    supRowCheck (supPos 114) 1 (supThr 114) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 115`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 115`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_115 :
    supRowCheck (supPos 115) 1 (supThr 115) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
