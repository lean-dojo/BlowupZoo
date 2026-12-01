/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 14, rows 252 to 396

The node tests of the tested `β` rows `252 ≤ a ≤ 396` of the stored even field 14 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 14 with `252 ≤ a ≤ 396`. -/
def field14Rows3 : List (ℕ × ℕ × ℕ) := [
  (252, 4, 3145875512181317632), (258, 4, 2511178844853714944), (264, 1, 2020659843084721152),
  (270, 3, 1813929851790804480), (276, 3, 1813402999492962816), (282, 3, 2972154802783882752),
  (288, 3, 4805961738956284928), (294, 3, 5375284823689976832), (300, 3, 4386306951215639552),
  (306, 3, 2755627996463911936), (312, 1, 1544279652354460672), (318, 4, 855573714323806592),
  (324, 4, 483446886582200064), (330, 4, 278580445434047904), (336, 4, 163488266440994752),
  (342, 4, 98180634600178496), (348, 4, 60097535447013432), (354, 4, 37176525000096056),
  (360, 4, 23204629808678540), (366, 4, 14663516577071476), (372, 4, 9430654194584938),
  (378, 4, 6200065379000190), (384, 4, 4154363437999448), (390, 4, 2832540308047645),
  (396, 4, 1960486827780831)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `14` in `field14Rows3`, with `252 ≤ a ≤ 396`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field14Rows3_all : field14Rows3.all (evenOpRowCheck 14) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
