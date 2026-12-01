/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 1, rows 0 to 104

The node tests of the tested `β` rows `0 ≤ a ≤ 104` of the stored even field 1 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 1 with `0 ≤ a ≤ 104`. -/
def field01Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 4, 3179604844233901056), (4, 4, 3178070923293242368), (8, 4, 3172349416855235072),
  (12, 4, 3161789638972613632), (16, 4, 3146104822077170688), (20, 4, 3130604496561046016),
  (24, 4, 3166611044742590976), (28, 4, 3250798947918043648), (32, 4, 3367903764856037888),
  (36, 4, 3507146822254585344), (40, 4, 3660709879677410304), (44, 4, 3823998429032824320),
  (48, 4, 3993879526279153152), (52, 4, 4166934972676210688), (56, 4, 4340700761096245248),
  (60, 4, 4512601329520488960), (64, 4, 4680167788634088448), (68, 4, 4848415975639533568),
  (72, 4, 5008148002276872192), (76, 4, 5162311758464177152), (80, 4, 5310565393733828608),
  (84, 4, 5449462039894470656), (88, 4, 5580401695778539520), (92, 4, 5704827711873641472),
  (96, 4, 5810330180815044608), (100, 4, 5920142827675235328), (104, 4, 6012932667087290368)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `1` in `field01Rows1`, with `0 ≤ a ≤ 104`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field01Rows1_all : field01Rows1.all (evenOpRowCheck 1) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
