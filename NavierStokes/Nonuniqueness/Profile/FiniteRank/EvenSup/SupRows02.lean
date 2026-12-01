/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 8 to 11 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 8`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612` is
at most `supThr 8`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_008 :
    supRowCheck (supPos 8) 1 (supThr 8) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 9`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612` is
at most `supThr 9`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_009 :
    supRowCheck (supPos 9) 1 (supThr 9) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 10`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 10`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_010 :
    supRowCheck (supPos 10) 1 (supThr 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 11`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 11`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_011 :
    supRowCheck (supPos 11) 1 (supThr 11) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
