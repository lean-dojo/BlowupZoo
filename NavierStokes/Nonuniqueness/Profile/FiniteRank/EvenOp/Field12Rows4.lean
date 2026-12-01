/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 12, rows 312 to 428

The node tests of the tested `β` rows `312 ≤ a ≤ 428` of the stored even field 12 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 12 with `312 ≤ a ≤ 428`. -/
def field12Rows4 : List (ℕ × ℕ × ℕ) := [
  (312, 3, 1436493411150404352), (316, 9, 872727956173653504), (320, 9, 531577723142053952),
  (324, 9, 323981571969765184), (328, 9, 198094169205116160), (332, 9, 124329237846184832),
  (336, 9, 79192237504453392), (340, 9, 50118608606224104), (344, 9, 31516207507439504),
  (348, 9, 19346382357610024), (352, 9, 11500489904719682), (356, 9, 6529929131600699),
  (360, 9, 3616366701976219), (364, 9, 2858943892495496), (368, 9, 2290174678233040),
  (372, 9, 1853097871239807), (376, 9, 1639597676384443), (380, 9, 1470548472132872),
  (384, 9, 1323016933011046), (388, 9, 1187869780991879), (392, 9, 1064656083249687),
  (396, 9, 951759504879529), (400, 9, 849186620788179), (404, 9, 756220301140183),
  (408, 9, 672127317258690), (412, 9, 595145845715040), (416, 9, 526910607223898),
  (420, 9, 464686405447378), (424, 9, 408448274182915), (428, 9, 358914360720872)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `12` in `field12Rows4`, with `312 ≤ a ≤ 428`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field12Rows4_all : field12Rows4.all (evenOpRowCheck 12) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
