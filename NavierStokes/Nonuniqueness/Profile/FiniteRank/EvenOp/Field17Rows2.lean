/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 17, rows 232 to 464

The node tests of the tested `β` rows `232 ≤ a ≤ 464` of the stored even field 17 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 17 with `232 ≤ a ≤ 464`. -/
def field17Rows2 : List (ℕ × ℕ × ℕ) := [
  (232, 9, 1483350175177530880), (240, 9, 1317919690955272192), (248, 9, 1343163511484538368),
  (256, 9, 1346714119031747072), (264, 9, 1189209577829449728), (272, 9, 1119274087789763200),
  (280, 9, 1202018821249335296), (288, 9, 1547705062853639168), (296, 9, 1708919562493002496),
  (304, 9, 1217118216479510528), (312, 9, 596151389344056192), (320, 9, 265720330667103712),
  (328, 9, 118999915387175760), (336, 9, 54450769478406112), (344, 9, 25769897487566092),
  (352, 9, 12512040962183150), (360, 9, 6166420805624563), (368, 9, 3083397547719495),
  (376, 9, 1592535355826174), (384, 9, 852884790689124), (392, 9, 469924955905456),
  (400, 9, 264546043003956), (408, 9, 151255951854553), (416, 9, 87268657319631),
  (424, 9, 50763106112236), (432, 9, 38056824692093), (440, 9, 28158266201971),
  (448, 9, 20338637216764), (456, 9, 14769581341887), (464, 9, 10523346336592)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `17` in `field17Rows2`, with `232 ≤ a ≤ 464`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field17Rows2_all : field17Rows2.all (evenOpRowCheck 17) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
