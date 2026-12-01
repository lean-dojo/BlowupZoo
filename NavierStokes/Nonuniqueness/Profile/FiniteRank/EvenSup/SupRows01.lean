/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 4 to 7 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 4`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612` is
at most `supThr 4`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_004 :
    supRowCheck (supPos 4) 1 (supThr 4) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 5`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612` is
at most `supThr 5`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_005 :
    supRowCheck (supPos 5) 1 (supThr 5) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 6`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612` is
at most `supThr 6`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_006 :
    supRowCheck (supPos 6) 1 (supThr 6) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 7`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612` is
at most `supThr 7`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_007 :
    supRowCheck (supPos 7) 1 (supThr 7) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
