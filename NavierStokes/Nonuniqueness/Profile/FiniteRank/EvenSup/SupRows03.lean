/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 12 to 15 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 12`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 12`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_012 :
    supRowCheck (supPos 12) 1 (supThr 12) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 13`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 13`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_013 :
    supRowCheck (supPos 13) 1 (supThr 13) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 14`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 14`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_014 :
    supRowCheck (supPos 14) 1 (supThr 14) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 15`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 15`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_015 :
    supRowCheck (supPos 15) 1 (supThr 15) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
