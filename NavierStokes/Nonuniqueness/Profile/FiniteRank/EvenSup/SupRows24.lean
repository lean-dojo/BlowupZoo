/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 96 to 99 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 96`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 96`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_096 :
    supRowCheck (supPos 96) 1 (supThr 96) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 97`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 97`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_097 :
    supRowCheck (supPos 97) 1 (supThr 97) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 98`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 98`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_098 :
    supRowCheck (supPos 98) 1 (supThr 98) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 99`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 99`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_099 :
    supRowCheck (supPos 99) 1 (supThr 99) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
