/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 16, rows 0 to 96

The node tests of the tested `β` rows `0 ≤ a ≤ 96` of the stored even field 16 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 16 with `0 ≤ a ≤ 96`. -/
def field16Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 6, 27743299919162906624), (2, 6, 27509964239257597952), (4, 6, 26815649569114130432),
  (6, 6, 25679227203490134016), (8, 6, 24132776410700974080), (10, 6, 22503270468503758848),
  (12, 6, 21142628871844624384), (14, 6, 19966311553845049344), (16, 6, 18869851520549836800),
  (18, 6, 17775255971845842944), (20, 6, 16640056631273138176), (22, 6, 15446709972689987584),
  (24, 6, 14927659941078796288), (28, 12, 15334533377257664512), (32, 12, 14317859858276149248),
  (36, 12, 12488876740283310080), (40, 12, 10514867610664675328), (44, 12, 8432850754219645952),
  (48, 6, 6749526841273971712), (52, 18, 6054221833461498880), (56, 18, 7249857215395783680),
  (60, 18, 7107834255004020736), (64, 18, 5849046149096144896), (68, 18, 5251248180065751040),
  (72, 2, 4610858446492110336), (78, 4, 3270363485421397504), (84, 4, 4153923848401139200),
  (90, 4, 4249801113921712640), (96, 4, 3256522273567073280)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `16` in `field16Rows1`, with `0 ≤ a ≤ 96`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field16Rows1_all : field16Rows1.all (evenOpRowCheck 16) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
