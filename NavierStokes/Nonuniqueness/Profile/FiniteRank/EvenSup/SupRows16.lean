/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 64 to 67 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 64`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 64`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_064 :
    supRowCheck (supPos 64) 1 (supThr 64) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 65`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 65`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_065 :
    supRowCheck (supPos 65) 1 (supThr 65) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 66`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 66`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_066 :
    supRowCheck (supPos 66) 1 (supThr 66) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 67`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 67`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_067 :
    supRowCheck (supPos 67) 1 (supThr 67) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
