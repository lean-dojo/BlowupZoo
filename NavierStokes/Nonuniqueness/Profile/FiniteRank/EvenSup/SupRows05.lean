/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 20 to 23 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 20`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 20`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_020 :
    supRowCheck (supPos 20) 1 (supThr 20) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 21`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 21`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_021 :
    supRowCheck (supPos 21) 1 (supThr 21) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 22`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 22`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_022 :
    supRowCheck (supPos 22) 1 (supThr 22) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 23`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 23`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_023 :
    supRowCheck (supPos 23) 1 (supThr 23) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
