/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 10, rows 0 to 84

The node tests of the tested `β` rows `0 ≤ a ≤ 84` of the stored even field 10 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 10 with `0 ≤ a ≤ 84`. -/
def field10Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 4, 29319857774261155840), (2, 4, 29199199767819642880), (4, 4, 28838123502831966208),
  (6, 4, 28240930573123827712), (8, 4, 27415920342325590016), (10, 4, 26374331490707240960),
  (12, 4, 25146707786082478080), (14, 4, 24068842163449157632), (16, 4, 23215613888867645440),
  (18, 4, 22511746631399856128), (20, 4, 21897258963991824384), (22, 4, 21331817767186229248),
  (24, 1, 20794629533405976576), (28, 9, 19780573076697040896), (32, 9, 18925084971038119936),
  (36, 9, 18260082483803881472), (40, 9, 17594139614562617344), (44, 9, 16704302790734987264),
  (48, 3, 15511301157917581312), (52, 12, 13989327457435224064), (56, 12, 12236054003247441920),
  (60, 12, 10376727282664798208), (64, 12, 8623608927540562944), (68, 12, 7337319354172582912),
  (72, 6, 6111657309431114752), (78, 6, 6109399664353750016), (84, 6, 6343847987243679744)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `10` in `field10Rows1`, with `0 ≤ a ≤ 84`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field10Rows1_all : field10Rows1.all (evenOpRowCheck 10) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
