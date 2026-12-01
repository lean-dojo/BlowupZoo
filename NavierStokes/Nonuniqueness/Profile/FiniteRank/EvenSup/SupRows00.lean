/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 0 to 3 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 0`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612` is
at most `supThr 0`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_000 :
    supRowCheck (supPos 0) 1 (supThr 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 1`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612` is
at most `supThr 1`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_001 :
    supRowCheck (supPos 1) 1 (supThr 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 2`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612` is
at most `supThr 2`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_002 :
    supRowCheck (supPos 2) 1 (supThr 2) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 3`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612` is
at most `supThr 3`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_003 :
    supRowCheck (supPos 3) 1 (supThr 3) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
