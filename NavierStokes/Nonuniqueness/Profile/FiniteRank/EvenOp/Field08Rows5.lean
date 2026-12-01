/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 8, rows 376 to 488

The node tests of the tested `β` rows `376 ≤ a ≤ 488` of the stored even field 8 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 8 with `376 ≤ a ≤ 488`. -/
def field08Rows5 : List (ℕ × ℕ × ℕ) := [
  (376, 6, 9993184047697448), (380, 6, 7669426167170414), (384, 6, 5910761389108064),
  (388, 6, 4571556339019614), (392, 6, 3546202095448400), (396, 6, 2757694035153023),
  (400, 6, 2148845787393874), (404, 6, 1677022350917168), (408, 6, 1310402357458816),
  (412, 6, 1024704705803772), (416, 6, 801564242626836), (420, 6, 627094360271021),
  (424, 6, 490445751603393), (428, 6, 383273021766387), (432, 6, 299206521252696),
  (436, 6, 233254501944372), (440, 6, 181568201134957), (444, 6, 140937934545575),
  (448, 6, 109103316465264), (452, 6, 84220785541406), (456, 6, 64746178014632),
  (460, 6, 54890231753445), (464, 6, 46371453710634), (468, 6, 39203922432840),
  (472, 6, 32829937338789), (476, 6, 27361596803028), (480, 6, 22723873617579),
  (484, 6, 18783593203722), (488, 6, 15313342384443)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `8` in `field08Rows5`, with `376 ≤ a ≤ 488`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field08Rows5_all : field08Rows5.all (evenOpRowCheck 8) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
