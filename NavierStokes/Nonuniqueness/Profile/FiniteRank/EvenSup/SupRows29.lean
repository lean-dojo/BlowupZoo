/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 116 to 119 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 116`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 116`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_116 :
    supRowCheck (supPos 116) 1 (supThr 116) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 117`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 117`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_117 :
    supRowCheck (supPos 117) 1 (supThr 117) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 118`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 118`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_118 :
    supRowCheck (supPos 118) 1 (supThr 118) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 119`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 119`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_119 :
    supRowCheck (supPos 119) 1 (supThr 119) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
