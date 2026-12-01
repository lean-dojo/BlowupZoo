/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 1, rows 216 to 280

The node tests of the tested `β` rows `216 ≤ a ≤ 280` of the stored even field 1 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 1 with `216 ≤ a ≤ 280`. -/
def field01Rows3 : List (ℕ × ℕ × ℕ) := [
  (216, 1, 6863023214360722432), (220, 3, 7039665485220281344), (224, 3, 7247875082535320576),
  (228, 3, 7498835787039182848), (232, 3, 7856597495441937408), (236, 3, 8358376931035094016),
  (240, 1, 9107947695389243392), (243, 4, 9812702708563298304), (246, 4, 10621859975928846336),
  (249, 4, 11484354774759745536), (252, 4, 12339842778009726976), (255, 4, 13098141083048515584),
  (258, 4, 13637032962661660672), (261, 4, 13802591290806638592), (264, 2, 13852173370816948224),
  (266, 2, 14131868783139553280), (268, 2, 14254908503112810496), (270, 2, 14049447249219682304),
  (272, 2, 15188214044084291584), (274, 2, 16990972355867805696), (276, 2, 18584837999984576512),
  (278, 2, 19957841854147692544), (280, 2, 21036941171939854336)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `1` in `field01Rows3`, with `216 ≤ a ≤ 280`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field01Rows3_all : field01Rows3.all (evenOpRowCheck 1) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
