/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 56 to 59 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 56`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 56`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_056 :
    supRowCheck (supPos 56) 1 (supThr 56) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 57`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 57`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_057 :
    supRowCheck (supPos 57) 1 (supThr 57) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 58`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 58`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_058 :
    supRowCheck (supPos 58) 1 (supThr 58) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 59`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 59`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_059 :
    supRowCheck (supPos 59) 1 (supThr 59) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
