/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 16 to 19 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 16`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 16`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_016 :
    supRowCheck (supPos 16) 1 (supThr 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 17`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 17`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_017 :
    supRowCheck (supPos 17) 1 (supThr 17) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 18`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 18`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_018 :
    supRowCheck (supPos 18) 1 (supThr 18) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 19`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 19`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_019 :
    supRowCheck (supPos 19) 1 (supThr 19) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
