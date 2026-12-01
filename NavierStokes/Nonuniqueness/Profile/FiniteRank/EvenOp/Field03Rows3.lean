/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 3, rows 172 to 270

The node tests of the tested `β` rows `172 ≤ a ≤ 270` of the stored even field 3 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 3 with `172 ≤ a ≤ 270`. -/
def field03Rows3 : List (ℕ × ℕ × ℕ) := [
  (172, 6, 2375696871186534400), (176, 6, 2426272330930388480), (180, 6, 2433735499530686464),
  (184, 6, 2399589407903285248), (188, 6, 2330238266861762560), (192, 6, 2346392668982228992),
  (196, 6, 2446804539916294656), (200, 6, 2591189008255533568), (204, 6, 2766669603900313600),
  (208, 6, 2961085511012157440), (212, 6, 3169592638785694720), (216, 2, 3387340458149258240),
  (220, 4, 3571494819698865152), (224, 4, 3713912839936297472), (228, 4, 3774030041231622144),
  (232, 4, 3725449396811845632), (236, 4, 3568112903738799104), (240, 4, 3315105069745673216),
  (244, 4, 3007406412731014656), (248, 4, 3233326182024122880), (252, 4, 3760631457399857664),
  (256, 4, 4415764989531735040), (260, 4, 5244180087820559360), (264, 1, 6281705279098118144),
  (267, 3, 7146931285565350912), (270, 3, 8136623423782952960)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `3` in `field03Rows3`, with `172 ≤ a ≤ 270`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field03Rows3_all : field03Rows3.all (evenOpRowCheck 3) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
