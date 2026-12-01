/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 68 to 71 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 68`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 68`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_068 :
    supRowCheck (supPos 68) 1 (supThr 68) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 69`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 69`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_069 :
    supRowCheck (supPos 69) 1 (supThr 69) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 70`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 70`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_070 :
    supRowCheck (supPos 70) 1 (supThr 70) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 71`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 71`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_071 :
    supRowCheck (supPos 71) 1 (supThr 71) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
