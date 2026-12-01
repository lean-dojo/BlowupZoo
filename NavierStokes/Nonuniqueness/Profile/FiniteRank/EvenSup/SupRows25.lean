/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 100 to 103 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 100`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 100`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_100 :
    supRowCheck (supPos 100) 1 (supThr 100) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 101`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 101`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_101 :
    supRowCheck (supPos 101) 1 (supThr 101) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 102`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 102`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_102 :
    supRowCheck (supPos 102) 1 (supThr 102) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 103`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 103`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_103 :
    supRowCheck (supPos 103) 1 (supThr 103) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
