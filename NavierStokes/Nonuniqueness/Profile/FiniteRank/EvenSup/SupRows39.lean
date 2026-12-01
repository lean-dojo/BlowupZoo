/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 156 to 159 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 156`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 156`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_156 :
    supRowCheck (supPos 156) 1 (supThr 156) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 157`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 157`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_157 :
    supRowCheck (supPos 157) 1 (supThr 157) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 158`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 158`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_158 :
    supRowCheck (supPos 158) 1 (supThr 158) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 159`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 159`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_159 :
    supRowCheck (supPos 159) 1 (supThr 159) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
