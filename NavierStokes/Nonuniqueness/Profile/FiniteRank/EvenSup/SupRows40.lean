/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 160 to 163 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 160`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 160`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_160 :
    supRowCheck (supPos 160) 1 (supThr 160) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 161`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 161`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_161 :
    supRowCheck (supPos 161) 1 (supThr 161) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 162`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 162`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_162 :
    supRowCheck (supPos 162) 1 (supThr 162) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 163`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 163`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_163 :
    supRowCheck (supPos 163) 1 (supThr 163) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
