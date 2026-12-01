/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 120 to 123 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 120`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 120`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_120 :
    supRowCheck (supPos 120) 1 (supThr 120) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 121`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 121`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_121 :
    supRowCheck (supPos 121) 1 (supThr 121) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 122`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 122`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_122 :
    supRowCheck (supPos 122) 1 (supThr 122) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 123`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 123`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_123 :
    supRowCheck (supPos 123) 1 (supThr 123) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
