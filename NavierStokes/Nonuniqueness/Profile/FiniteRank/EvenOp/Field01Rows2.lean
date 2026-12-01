/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 1, rows 108 to 212

The node tests of the tested `β` rows `108 ≤ a ≤ 212` of the stored even field 1 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 1 with `108 ≤ a ≤ 212`. -/
def field01Rows2 : List (ℕ × ℕ × ℕ) := [
  (108, 4, 6087125424182496256), (112, 4, 6162469594487148544), (116, 4, 6226129581701026816),
  (120, 4, 6272661695514734592), (124, 4, 6302660367286389760), (128, 4, 6327130262799128576),
  (132, 4, 6349872910433164288), (136, 4, 6358802914991517696), (140, 4, 6355283481074126848),
  (144, 4, 6340938834044503040), (148, 4, 6317690410367094784), (152, 4, 6287710273462451200),
  (156, 4, 6253403625441960960), (160, 4, 6217341693927500800), (164, 4, 6182220295541200896),
  (168, 4, 6150783757521226752), (172, 4, 6125784147974893568), (176, 4, 6109912375174819840),
  (180, 4, 6105752370066851840), (184, 4, 6115712974405885952), (188, 4, 6141941134938668032),
  (192, 4, 6186220789124096000), (196, 4, 6249814293024552960), (200, 4, 6333358413094690816),
  (204, 4, 6436769441232412672), (208, 4, 6559371592183172096), (212, 4, 6700320340718119936)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `1` in `field01Rows2`, with `108 ≤ a ≤ 212`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field01Rows2_all : field01Rows2.all (evenOpRowCheck 1) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
