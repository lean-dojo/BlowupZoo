/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 1, rows 282 to 344

The node tests of the tested `β` rows `282 ≤ a ≤ 344` of the stored even field 1 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 1 with `282 ≤ a ≤ 344`. -/
def field01Rows4 : List (ℕ × ℕ × ℕ) := [
  (282, 2, 21753567310528165888), (284, 2, 22060982575860815872), (286, 2, 21889551307612383232),
  (288, 1, 21152780649030428672), (290, 3, 20054815199413897216), (292, 3, 19627438304070428672),
  (294, 3, 18827818563168724992), (296, 3, 17160363772906420224), (298, 3, 14966722426279309312),
  (300, 3, 12640336130539352064), (302, 3, 10386169147552167936), (304, 3, 8431656419540003840),
  (306, 3, 6803549809890054144), (308, 3, 5501770746996041728), (310, 3, 4474357965088080896),
  (312, 1, 3664738869860746752), (316, 4, 2509882060230281216), (320, 4, 1762924617375347456),
  (324, 4, 1266090621886805760), (328, 4, 926321547043179904), (332, 4, 688249747993264256),
  (336, 4, 517924720127228160), (340, 4, 393862899776380288), (344, 4, 302096909708321600)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `1` in `field01Rows4`, with `282 ≤ a ≤ 344`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field01Rows4_all : field01Rows4.all (evenOpRowCheck 1) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
