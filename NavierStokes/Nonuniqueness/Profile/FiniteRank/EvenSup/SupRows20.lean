/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 80 to 83 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 80`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 80`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_080 :
    supRowCheck (supPos 80) 1 (supThr 80) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 81`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 81`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_081 :
    supRowCheck (supPos 81) 1 (supThr 81) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 82`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 82`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_082 :
    supRowCheck (supPos 82) 1 (supThr 82) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 83`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 83`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_083 :
    supRowCheck (supPos 83) 1 (supThr 83) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
