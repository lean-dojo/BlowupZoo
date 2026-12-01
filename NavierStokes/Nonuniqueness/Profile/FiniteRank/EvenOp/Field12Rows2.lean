/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 12, rows 76 to 192

The node tests of the tested `β` rows `76 ≤ a ≤ 192` of the stored even field 12 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 12 with `76 ≤ a ≤ 192`. -/
def field12Rows2 : List (ℕ × ℕ × ℕ) := [
  (76, 9, 5229366770698357760), (80, 9, 5276945302556761088), (84, 9, 5036059767960288256),
  (88, 9, 4535175313939397632), (92, 9, 3812850902673447424), (96, 9, 2925621687245657088),
  (100, 9, 2681700194797970432), (104, 9, 3033000767983046144), (108, 9, 3025515576044771840),
  (112, 9, 2723272946583497216), (116, 9, 2360885812468152320), (120, 9, 2015168607344082432),
  (124, 9, 1725957586432057344), (128, 9, 1511080196860522752), (132, 9, 1644238972368923136),
  (136, 9, 1762702069803723264), (140, 9, 1944479960023517184), (144, 9, 1861662465603032832),
  (148, 9, 1659192268392117248), (152, 9, 1489667071494330624), (156, 9, 1258408445415751936),
  (160, 9, 1074764029342738560), (164, 9, 1033407005540630272), (168, 9, 1229728250338717184),
  (172, 9, 1455867581044686848), (176, 9, 1530115193161337856), (180, 9, 1446338494911671808),
  (184, 9, 1244608843645313280), (188, 9, 1263062353277950720), (192, 9, 1437923280713761280)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `12` in `field12Rows2`, with `76 ≤ a ≤ 192`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field12Rows2_all : field12Rows2.all (evenOpRowCheck 12) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
