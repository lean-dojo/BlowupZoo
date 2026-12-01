/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 3, rows 81 to 168

The node tests of the tested `β` rows `81 ≤ a ≤ 168` of the stored even field 3 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 3 with `81 ≤ a ≤ 168`. -/
def field03Rows2 : List (ℕ × ℕ × ℕ) := [
  (81, 4, 12840293092492763136), (84, 4, 12580152570855415808), (87, 4, 12290230947304951808),
  (90, 4, 11953733555740532736), (93, 4, 11600155470219335680), (96, 4, 11190240468736919552),
  (99, 4, 10786632881202524160), (102, 4, 10332837705701230592), (105, 4, 9870080454967205888),
  (108, 4, 9388416187788279808), (111, 4, 8876201102138132480), (114, 4, 8382333749740535808),
  (117, 4, 7858649642207472640), (120, 4, 7347220474897688576), (124, 4, 6659516025399262208),
  (128, 4, 5998438178582077440), (132, 4, 5347363908677633024), (136, 4, 4747653153798067200),
  (140, 4, 4193845308139102208), (144, 4, 3689559220937831936), (148, 4, 3245458606791630848),
  (152, 4, 2873949458204071936), (156, 4, 2623977710568904192), (160, 4, 2445670969872463360),
  (164, 4, 2289963927710314240), (168, 2, 2294407710025083648)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `3` in `field03Rows2`, with `81 ≤ a ≤ 168`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field03Rows2_all : field03Rows2.all (evenOpRowCheck 3) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
