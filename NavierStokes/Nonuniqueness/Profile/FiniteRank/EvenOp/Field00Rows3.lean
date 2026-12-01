/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 0, rows 216 to 271

The node tests of the tested `β` rows `216 ≤ a ≤ 271` of the stored even field 0 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 0 with `216 ≤ a ≤ 271`. -/
def field00Rows3 : List (ℕ × ℕ × ℕ) := [
  (216, 4, 3564633314640037888), (220, 4, 3785576648668052480), (224, 4, 4125455548298762752),
  (228, 4, 4684116183351289856), (232, 4, 5337658921053872128), (236, 4, 7302021447773218816),
  (240, 2, 10832770516038932480), (244, 2, 15650621125519517696), (248, 2, 22131445043475474432),
  (252, 2, 30684943294316910592), (256, 2, 41069779684483344384), (260, 2, 51547580984350115840),
  (264, 1, 59350569828149151744), (265, 1, 60613693645882599424), (266, 1, 61587193267909036032),
  (267, 1, 62300067616578693120), (268, 1, 62802488404166887424), (269, 1, 63177765414697371648),
  (270, 1, 65770754471520839680), (271, 1, 69395907816813545472)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `0` in `field00Rows3`, with `216 ≤ a ≤ 271`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field00Rows3_all : field00Rows3.all (evenOpRowCheck 0) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
