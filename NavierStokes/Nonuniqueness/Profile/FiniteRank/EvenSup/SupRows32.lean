/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 128 to 131 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 128`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 128`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_128 :
    supRowCheck (supPos 128) 1 (supThr 128) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 129`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 129`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_129 :
    supRowCheck (supPos 129) 1 (supThr 129) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 130`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 130`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_130 :
    supRowCheck (supPos 130) 1 (supThr 130) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 131`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 131`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_131 :
    supRowCheck (supPos 131) 1 (supThr 131) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
