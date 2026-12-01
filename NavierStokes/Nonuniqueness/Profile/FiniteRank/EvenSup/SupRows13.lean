/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 52 to 55 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 52`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 52`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_052 :
    supRowCheck (supPos 52) 1 (supThr 52) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 53`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 53`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_053 :
    supRowCheck (supPos 53) 1 (supThr 53) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 54`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 54`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_054 :
    supRowCheck (supPos 54) 1 (supThr 54) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 55`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 55`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_055 :
    supRowCheck (supPos 55) 1 (supThr 55) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
