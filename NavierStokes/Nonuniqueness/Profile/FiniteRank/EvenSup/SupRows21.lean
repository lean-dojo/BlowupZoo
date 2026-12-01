/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 84 to 87 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 84`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 84`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_084 :
    supRowCheck (supPos 84) 1 (supThr 84) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 85`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 85`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_085 :
    supRowCheck (supPos 85) 1 (supThr 85) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 86`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 86`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_086 :
    supRowCheck (supPos 86) 1 (supThr 86) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 87`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 87`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_087 :
    supRowCheck (supPos 87) 1 (supThr 87) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
