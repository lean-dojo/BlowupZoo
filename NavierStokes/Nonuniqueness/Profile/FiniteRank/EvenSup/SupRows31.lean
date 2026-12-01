/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 124 to 127 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 124`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 124`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_124 :
    supRowCheck (supPos 124) 1 (supThr 124) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 125`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 125`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_125 :
    supRowCheck (supPos 125) 1 (supThr 125) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 126`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 126`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_126 :
    supRowCheck (supPos 126) 1 (supThr 126) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 127`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 127`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_127 :
    supRowCheck (supPos 127) 1 (supThr 127) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
