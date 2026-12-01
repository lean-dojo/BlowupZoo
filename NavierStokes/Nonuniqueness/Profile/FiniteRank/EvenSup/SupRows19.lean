/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 76 to 79 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 76`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 76`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_076 :
    supRowCheck (supPos 76) 1 (supThr 76) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 77`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 77`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_077 :
    supRowCheck (supPos 77) 1 (supThr 77) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 78`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 78`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_078 :
    supRowCheck (supPos 78) 1 (supThr 78) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 79`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 79`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_079 :
    supRowCheck (supPos 79) 1 (supThr 79) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
