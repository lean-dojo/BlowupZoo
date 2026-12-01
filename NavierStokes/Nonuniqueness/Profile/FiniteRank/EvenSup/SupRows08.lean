/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 32 to 35 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 32`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 32`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_032 :
    supRowCheck (supPos 32) 1 (supThr 32) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 33`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 33`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_033 :
    supRowCheck (supPos 33) 1 (supThr 33) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 34`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 34`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_034 :
    supRowCheck (supPos 34) 1 (supThr 34) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 35`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 35`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_035 :
    supRowCheck (supPos 35) 1 (supThr 35) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
