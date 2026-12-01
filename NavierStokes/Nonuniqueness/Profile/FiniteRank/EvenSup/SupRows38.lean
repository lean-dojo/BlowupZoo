/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 152 to 155 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 152`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 152`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_152 :
    supRowCheck (supPos 152) 1 (supThr 152) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 153`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 153`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_153 :
    supRowCheck (supPos 153) 1 (supThr 153) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 154`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 154`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_154 :
    supRowCheck (supPos 154) 1 (supThr 154) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 155`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 155`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_155 :
    supRowCheck (supPos 155) 1 (supThr 155) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
