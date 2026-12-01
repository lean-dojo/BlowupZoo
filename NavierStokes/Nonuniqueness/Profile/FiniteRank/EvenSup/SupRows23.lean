/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 92 to 95 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 92`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 92`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_092 :
    supRowCheck (supPos 92) 1 (supThr 92) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 93`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 93`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_093 :
    supRowCheck (supPos 93) 1 (supThr 93) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 94`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 94`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_094 :
    supRowCheck (supPos 94) 1 (supThr 94) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 95`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 95`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_095 :
    supRowCheck (supPos 95) 1 (supThr 95) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
