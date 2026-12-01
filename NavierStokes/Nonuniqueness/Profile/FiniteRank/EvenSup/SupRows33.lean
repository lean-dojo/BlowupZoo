/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 132 to 135 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 132`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 132`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_132 :
    supRowCheck (supPos 132) 1 (supThr 132) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 133`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 133`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_133 :
    supRowCheck (supPos 133) 1 (supThr 133) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 134`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 134`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_134 :
    supRowCheck (supPos 134) 1 (supThr 134) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 135`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 135`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_135 :
    supRowCheck (supPos 135) 1 (supThr 135) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
