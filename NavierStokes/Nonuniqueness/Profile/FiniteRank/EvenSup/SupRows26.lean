/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 104 to 107 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 104`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 104`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_104 :
    supRowCheck (supPos 104) 1 (supThr 104) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 105`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 105`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_105 :
    supRowCheck (supPos 105) 1 (supThr 105) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 106`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 106`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_106 :
    supRowCheck (supPos 106) 1 (supThr 106) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 107`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 107`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_107 :
    supRowCheck (supPos 107) 1 (supThr 107) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
