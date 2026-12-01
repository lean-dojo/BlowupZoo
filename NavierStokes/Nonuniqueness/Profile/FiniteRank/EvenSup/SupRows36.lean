/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 144 to 147 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 144`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 144`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_144 :
    supRowCheck (supPos 144) 1 (supThr 144) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 145`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 145`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_145 :
    supRowCheck (supPos 145) 1 (supThr 145) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 146`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 146`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_146 :
    supRowCheck (supPos 146) 1 (supThr 146) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 147`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 147`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_147 :
    supRowCheck (supPos 147) 1 (supThr 147) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
