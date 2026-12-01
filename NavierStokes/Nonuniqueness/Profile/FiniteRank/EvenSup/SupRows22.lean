/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 88 to 91 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 88`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 88`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_088 :
    supRowCheck (supPos 88) 1 (supThr 88) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 89`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 89`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_089 :
    supRowCheck (supPos 89) 1 (supThr 89) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 90`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 90`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_090 :
    supRowCheck (supPos 90) 1 (supThr 90) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 91`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 91`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_091 :
    supRowCheck (supPos 91) 1 (supThr 91) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
