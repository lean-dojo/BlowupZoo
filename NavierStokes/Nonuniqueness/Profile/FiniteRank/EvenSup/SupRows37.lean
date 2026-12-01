/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 148 to 151 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 148`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 148`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_148 :
    supRowCheck (supPos 148) 1 (supThr 148) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 149`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 149`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_149 :
    supRowCheck (supPos 149) 1 (supThr 149) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 150`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 150`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_150 :
    supRowCheck (supPos 150) 1 (supThr 150) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 151`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 151`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_151 :
    supRowCheck (supPos 151) 1 (supThr 151) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
