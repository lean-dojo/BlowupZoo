/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 7, rows 172 to 284

The node tests of the tested `β` rows `172 ≤ a ≤ 284` of the stored even field 7 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 7 with `172 ≤ a ≤ 284`. -/
def field07Rows3 : List (ℕ × ℕ × ℕ) := [
  (172, 6, 2802143588277036544), (176, 6, 2645096370251176448), (180, 6, 2490113943447299584),
  (184, 6, 2266686091599754752), (188, 6, 2059289050558070784), (192, 6, 1837939221460505600),
  (196, 6, 1701700641024371968), (200, 6, 1626345436045041664), (204, 6, 1682198008525132032),
  (208, 6, 1889906542599517696), (212, 6, 2119607068890684416), (216, 6, 2367165296156544000),
  (220, 6, 2533895851022588928), (224, 6, 2882432488556904960), (228, 6, 3186227568065399296),
  (232, 6, 3339117011593249792), (236, 6, 3280787663964164608), (240, 6, 3385097678601182720),
  (244, 6, 3705213118784295424), (248, 6, 4202850028123556864), (252, 6, 4898653369284442112),
  (256, 6, 5681847404208855040), (260, 6, 6414133128299024384), (264, 6, 6990835707932497920),
  (268, 6, 6721737695406844928), (272, 6, 8079113814285313024), (276, 6, 10089780593501358080),
  (280, 6, 11292515413514483712), (284, 6, 11966340638892130304)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `7` in `field07Rows3`, with `172 ≤ a ≤ 284`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field07Rows3_all : field07Rows3.all (evenOpRowCheck 7) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
