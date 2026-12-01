/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 72 to 75 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 72`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 72`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_072 :
    supRowCheck (supPos 72) 1 (supThr 72) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 73`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 73`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_073 :
    supRowCheck (supPos 73) 1 (supThr 73) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 74`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 74`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_074 :
    supRowCheck (supPos 74) 1 (supThr 74) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 75`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 75`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_075 :
    supRowCheck (supPos 75) 1 (supThr 75) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
