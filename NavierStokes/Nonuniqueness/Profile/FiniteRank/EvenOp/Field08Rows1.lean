/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 8, rows 0 to 57

The node tests of the tested `β` rows `0 ≤ a ≤ 57` of the stored even field 8 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 8 with `0 ≤ a ≤ 57`. -/
def field08Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 2, 23473280471094282240), (2, 2, 23404315781942773760), (4, 2, 23197485906258266112),
  (6, 2, 22854299704483031040), (8, 2, 22378188162032379904), (10, 2, 21773769318279313408),
  (12, 2, 21047034607786776576), (14, 2, 20253192556010702848), (16, 2, 19626238662087325696),
  (18, 2, 19152746157874829312), (20, 2, 18785164895031515136), (22, 2, 18485970176376989696),
  (24, 2, 18229419019209758720), (27, 4, 17887814018409500672), (30, 4, 17570993981652219904),
  (33, 4, 17265311617053085696), (36, 4, 16954461930066458624), (39, 4, 16629962114613209088),
  (42, 4, 16264424728770609152), (45, 4, 15834490930554206208), (48, 2, 15321049880889921536),
  (51, 6, 14707885435274979328), (54, 6, 13984561797853321216), (57, 6, 13160674951989499904)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `8` in `field08Rows1`, with `0 ≤ a ≤ 57`, satisfies
the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`. -/
theorem field08Rows1_all : field08Rows1.all (evenOpRowCheck 8) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
