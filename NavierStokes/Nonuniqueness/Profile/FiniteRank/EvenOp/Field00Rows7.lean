/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 0, rows 376 to 480

The node tests of the tested `β` rows `376 ≤ a ≤ 480` of the stored even field 0 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 0 with `376 ≤ a ≤ 480`. -/
def field00Rows7 : List (ℕ × ℕ × ℕ) := [
  (376, 4, 314224948835701184), (380, 4, 258251817765542176), (384, 4, 213018261131081376),
  (388, 4, 176272427034747616), (392, 4, 146277462787548320), (396, 4, 121687103477455680),
  (400, 4, 101446573687125936), (404, 4, 84727371540305824), (408, 4, 70872199253886824),
  (412, 4, 59357310052488160), (416, 4, 49761794931152528), (420, 4, 41748673076536816),
  (424, 4, 35042653561741860), (428, 4, 29421217360574180), (432, 4, 24701755472538068),
  (436, 4, 20734473694417172), (440, 4, 17396596316415790), (444, 4, 14585859397778848),
  (448, 4, 12217796749789962), (452, 4, 10222300607206350), (456, 4, 8540533303197493),
  (460, 4, 7123522364586768), (464, 4, 5930082945434901), (468, 4, 4925715240322139),
  (472, 4, 4081182011859833), (476, 4, 3371823427084192), (480, 4, 2777143438077510)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `0` in `field00Rows7`, with `376 ≤ a ≤ 480`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field00Rows7_all : field00Rows7.all (evenOpRowCheck 0) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
