/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 14, rows 0 to 90

The node tests of the tested `β` rows `0 ≤ a ≤ 90` of the stored even field 14 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 14 with `0 ≤ a ≤ 90`. -/
def field14Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 6, 27154094150241232896), (2, 6, 26982415981429254144), (4, 6, 26470282547591960576),
  (6, 6, 25627893934800205824), (8, 6, 24473158541130463232), (10, 6, 23047402847343659008),
  (12, 6, 21743877682764802048), (14, 6, 20669838855199688704), (16, 6, 19734329240533493760),
  (18, 6, 18866150532454586368), (20, 6, 18013115317375819776), (22, 6, 17158782135104317440),
  (24, 6, 16320217953799426048), (28, 12, 15047368330058870784), (32, 12, 14667030376775200768),
  (36, 12, 14161200732507486208), (40, 12, 13078181037908002816), (44, 12, 11496289963535706112),
  (48, 12, 9617491169720158208), (52, 12, 7736303702559842304), (56, 12, 6329515667956571136),
  (60, 12, 5663249848493272064), (64, 12, 6419681809449451520), (68, 12, 6301195975331190784),
  (72, 2, 5681395831153393664), (78, 2, 5343968371774964736), (84, 2, 4465242457548834304),
  (90, 2, 3122952065989181440)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `14` in `field14Rows1`, with `0 ≤ a ≤ 90`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field14Rows1_all : field14Rows1.all (evenOpRowCheck 14) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
