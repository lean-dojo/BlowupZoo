/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 108 to 111 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 108`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 108`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_108 :
    supRowCheck (supPos 108) 1 (supThr 108) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 109`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 109`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_109 :
    supRowCheck (supPos 109) 1 (supThr 109) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 110`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 110`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_110 :
    supRowCheck (supPos 110) 1 (supThr 110) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 111`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 111`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_111 :
    supRowCheck (supPos 111) 1 (supThr 111) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
