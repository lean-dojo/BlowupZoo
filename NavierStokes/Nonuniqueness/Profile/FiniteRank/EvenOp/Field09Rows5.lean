/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 9, rows 428 to 548

The node tests of the tested `β` rows `428 ≤ a ≤ 548` of the stored even field 9 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 9 with `428 ≤ a ≤ 548`. -/
def field09Rows5 : List (ℕ × ℕ × ℕ) := [
  (428, 12, 727343797306730), (432, 12, 585295321177810), (436, 12, 471173719421589),
  (440, 12, 379478054958667), (444, 12, 305524332373846), (448, 12, 245867523232955),
  (452, 12, 197762632023461), (456, 12, 159047283924594), (460, 12, 127669805092906),
  (464, 12, 102342326338427), (468, 12, 81929697907618), (472, 12, 65493525353961),
  (476, 12, 52186250279813), (480, 12, 41528643709539), (484, 12, 32945160960022),
  (488, 12, 26070309595395), (492, 12, 20532097084454), (496, 12, 16131369919035),
  (500, 12, 12606344301976), (504, 12, 9815215173639), (508, 12, 7589153438282),
  (512, 12, 5857252096777), (516, 12, 4491235823915), (520, 12, 3426952571108),
  (524, 12, 2598058393007), (528, 12, 1951819805339), (532, 12, 1454268803535),
  (536, 12, 1085628069702), (540, 12, 805359524759), (544, 12, 623172816085),
  (548, 12, 490123887418)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `9` in `field09Rows5`, with `428 ≤ a ≤ 548`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field09Rows5_all : field09Rows5.all (evenOpRowCheck 9) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
