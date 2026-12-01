/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 136 to 139 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 136`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 136`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_136 :
    supRowCheck (supPos 136) 1 (supThr 136) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 137`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 137`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_137 :
    supRowCheck (supPos 137) 1 (supThr 137) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 138`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 138`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_138 :
    supRowCheck (supPos 138) 1 (supThr 138) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 139`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 139`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_139 :
    supRowCheck (supPos 139) 1 (supThr 139) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
