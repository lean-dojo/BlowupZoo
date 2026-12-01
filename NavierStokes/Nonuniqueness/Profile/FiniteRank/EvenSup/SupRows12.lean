/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 48 to 51 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 48`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 48`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_048 :
    supRowCheck (supPos 48) 1 (supThr 48) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 49`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 49`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_049 :
    supRowCheck (supPos 49) 1 (supThr 49) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 50`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 50`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_050 :
    supRowCheck (supPos 50) 1 (supThr 50) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 51`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 51`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_051 :
    supRowCheck (supPos 51) 1 (supThr 51) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
