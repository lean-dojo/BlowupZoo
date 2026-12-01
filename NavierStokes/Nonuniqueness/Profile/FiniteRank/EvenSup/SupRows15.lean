/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 60 to 63 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 60`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 60`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_060 :
    supRowCheck (supPos 60) 1 (supThr 60) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 61`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 61`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_061 :
    supRowCheck (supPos 61) 1 (supThr 61) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 62`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 62`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_062 :
    supRowCheck (supPos 62) 1 (supThr 62) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 63`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 63`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_063 :
    supRowCheck (supPos 63) 1 (supThr 63) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
