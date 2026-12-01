/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 168 to 168 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 168`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 168`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_168 :
    supRowCheck (supPos 168) 1 (supThr 168) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
