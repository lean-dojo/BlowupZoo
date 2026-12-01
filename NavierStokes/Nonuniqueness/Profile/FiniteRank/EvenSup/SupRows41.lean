/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 164 to 167 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 164`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 164`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_164 :
    supRowCheck (supPos 164) 1 (supThr 164) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 165`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 165`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_165 :
    supRowCheck (supPos 165) 1 (supThr 165) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 166`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 166`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_166 :
    supRowCheck (supPos 166) 1 (supThr 166) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 167`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 167`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_167 :
    supRowCheck (supPos 167) 1 (supThr 167) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
