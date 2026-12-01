/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 4, rows 282 to 372

The node tests of the tested `β` rows `282 ≤ a ≤ 372` of the stored even field 4 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 4 with `282 ≤ a ≤ 372`. -/
def field04Rows4 : List (ℕ × ℕ × ℕ) := [
  (282, 3, 18158614611234242560), (285, 3, 18750030933345142784), (288, 3, 18431070703134074880),
  (291, 3, 17999354505089343488), (294, 3, 16745962191516102656), (297, 3, 14140319569236926464),
  (300, 3, 10951618040681312256), (303, 3, 8015149152592158720), (306, 3, 5747041254159772672),
  (309, 3, 4126346780707479040), (312, 1, 2999262990020533760), (316, 4, 2006006964605605888),
  (320, 4, 1373786668217265152), (324, 4, 961014532179817472), (328, 4, 684622721915445120),
  (332, 4, 495315378526746112), (336, 2, 363051567126243840), (340, 6, 269045789264623200),
  (344, 6, 201249743033514048), (348, 6, 151732634240160064), (352, 6, 115155006024548128),
  (356, 6, 87876636665431536), (360, 6, 67380148843466024), (364, 6, 51889668061026784),
  (368, 6, 40138061619197696), (372, 6, 31206916987132568)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `4` in `field04Rows4`, with `282 ≤ a ≤ 372`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field04Rows4_all : field04Rows4.all (evenOpRowCheck 4) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
