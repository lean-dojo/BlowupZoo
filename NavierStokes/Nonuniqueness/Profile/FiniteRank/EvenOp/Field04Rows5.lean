/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 4, rows 376 to 488

The node tests of the tested `β` rows `376 ≤ a ≤ 488` of the stored even field 4 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 4 with `376 ≤ a ≤ 488`. -/
def field04Rows5 : List (ℕ × ℕ × ℕ) := [
  (376, 6, 24387875977506884), (380, 6, 19139771602368420), (384, 6, 15076391831180630),
  (388, 6, 11913623696633102), (392, 6, 9440158498554372), (396, 6, 7497477408157684),
  (400, 6, 5966457430123663), (404, 6, 4755412947055278), (408, 6, 3794983301460272),
  (412, 6, 3031372633648622), (416, 6, 2422869946449914), (420, 6, 1937158064979756),
  (424, 6, 1548861380024936), (428, 6, 1238193535523396), (432, 6, 989269280761718),
  (436, 6, 789824635245640), (440, 6, 629854491369695), (444, 6, 501653724816119),
  (448, 6, 398923530299025), (452, 6, 316559092783494), (456, 6, 250714825417191),
  (460, 6, 198063449258171), (464, 6, 156031698226407), (468, 6, 122570864893709),
  (472, 6, 95935185566165), (476, 6, 74766457719612), (480, 6, 58790710708798),
  (484, 6, 46828611011625), (488, 6, 37164413843688)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `4` in `field04Rows5`, with `376 ≤ a ≤ 488`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field04Rows5_all : field04Rows5.all (evenOpRowCheck 4) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
