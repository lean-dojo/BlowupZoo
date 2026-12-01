/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 8, rows 60 to 160

The node tests of the tested `β` rows `60 ≤ a ≤ 160` of the stored even field 8 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 8 with `60 ≤ a ≤ 160`. -/
def field08Rows2 : List (ℕ × ℕ × ℕ) := [
  (60, 6, 12269146870831204352), (63, 6, 11302627418282942464), (66, 6, 10284090727983224832),
  (69, 6, 9239032571247661056), (72, 2, 8214179461945478144), (76, 4, 6910410706094192640),
  (80, 4, 5912771600610280448), (84, 4, 5016016288811793408), (88, 4, 4421033401638264320),
  (92, 4, 4556880971838122496), (96, 4, 5055272635706463232), (100, 4, 5457541203621566464),
  (104, 4, 5701104042497967104), (108, 4, 5774384175024985088), (112, 4, 5677455435296059392),
  (116, 4, 5425717803298916352), (120, 4, 5037287698219770880), (124, 4, 4522037833556670976),
  (128, 4, 3906262301244234240), (132, 4, 3224943277763113984), (136, 4, 2524823751264647168),
  (140, 4, 2173155933829411328), (144, 2, 2278231065972511744), (148, 6, 2307954612294729728),
  (152, 6, 2282268091140319488), (156, 6, 2220467674693294592), (160, 6, 2157351744310498048)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `8` in `field08Rows2`, with `60 ≤ a ≤ 160`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field08Rows2_all : field08Rows2.all (evenOpRowCheck 8) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
