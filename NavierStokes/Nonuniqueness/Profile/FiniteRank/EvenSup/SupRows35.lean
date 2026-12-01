/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 140 to 143 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 140`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 140`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_140 :
    supRowCheck (supPos 140) 1 (supThr 140) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 141`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 141`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_141 :
    supRowCheck (supPos 141) 1 (supThr 141) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 142`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 142`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_142 :
    supRowCheck (supPos 142) 1 (supThr 142) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 143`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 143`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_143 :
    supRowCheck (supPos 143) 1 (supThr 143) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
