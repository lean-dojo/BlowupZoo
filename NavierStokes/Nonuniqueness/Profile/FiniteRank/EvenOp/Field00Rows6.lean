/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 0, rows 306 to 372

The node tests of the tested `β` rows `306 ≤ a ≤ 372` of the stored even field 0 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 0 with `306 ≤ a ≤ 372`. -/
def field00Rows6 : List (ℕ × ℕ × ℕ) := [
  (306, 1, 40904246935357663232), (307, 1, 36850563176855468032), (308, 1, 33166493471824246784),
  (309, 1, 29851538167986051072), (310, 1, 26888370977420052480), (311, 1, 24250216356048771072),
  (312, 1, 21906113158073247744), (316, 4, 14862426126686259200), (320, 4, 10385384076462104576),
  (324, 4, 7444041803609939968), (328, 4, 5450771841263883264), (332, 4, 4063616316454565376),
  (336, 4, 3076074143621793792), (340, 4, 2359110247309382656), (344, 4, 1829680924583634944),
  (348, 4, 1433009711866584320), (352, 4, 1131951484494079488), (356, 4, 900848235028515584),
  (360, 4, 721688733511465472), (364, 4, 581614338546541184), (368, 4, 471303376733482240),
  (372, 4, 383903972170399680)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `0` in `field00Rows6`, with `306 ≤ a ≤ 372`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field00Rows6_all : field00Rows6.all (evenOpRowCheck 0) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
