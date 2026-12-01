/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 44 to 47 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 44`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 44`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_044 :
    supRowCheck (supPos 44) 1 (supThr 44) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 45`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 45`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_045 :
    supRowCheck (supPos 45) 1 (supThr 45) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 46`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 46`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_046 :
    supRowCheck (supPos 46) 1 (supThr 46) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 47`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 47`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_047 :
    supRowCheck (supPos 47) 1 (supThr 47) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
