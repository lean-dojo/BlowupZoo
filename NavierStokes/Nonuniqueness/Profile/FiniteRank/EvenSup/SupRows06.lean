/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.RowCheck
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenSup.SupRowData

/-!
# The rows 24 to 27 of the pointwise bound

Kernel reduction of the row checks.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenSup

set_option maxRecDepth 100000 in
/-- At β row `supPos 24`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 24`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_024 :
    supRowCheck (supPos 24) 1 (supThr 24) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 25`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 25`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_025 :
    supRowCheck (supPos 25) 1 (supThr 25) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 26`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 26`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_026 :
    supRowCheck (supPos 26) 1 (supThr 26) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- At β row `supPos 27`, the sum of the 57 squared stored factor values at every θ node `b ≤ 612`
is at most `supThr 27`; the factor integers are at scale `2^220`. -/
theorem supRowCheck_027 :
    supRowCheck (supPos 27) 1 (supThr 27) = true := by
  decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenSup
