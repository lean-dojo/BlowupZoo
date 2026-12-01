/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 11, rows 96 to 252

The node tests of the tested `β` rows `96 ≤ a ≤ 252` of the stored even field 11 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 11 with `96 ≤ a ≤ 252`. -/
def field11Rows2 : List (ℕ × ℕ × ℕ) := [
  (96, 4, 4592870950494620160), (102, 4, 3287109934353205760), (108, 4, 3338590489761683968),
  (114, 4, 3552929912837779968), (120, 4, 3250296463061472768), (126, 4, 2856033340444712960),
  (132, 4, 2367354115549564928), (138, 4, 1796104982614606336), (144, 4, 2028113765903869440),
  (150, 4, 2332374426667599360), (156, 4, 2151465911526178048), (162, 4, 1868156600655793152),
  (168, 4, 1626132108008291328), (174, 4, 1574738514020461568), (180, 4, 1824267776402631168),
  (186, 4, 1923849058969765120), (192, 4, 1844109811806546688), (198, 4, 1825084687133578496),
  (204, 4, 1847621375766295808), (210, 4, 1787329294812447232), (216, 4, 1966120873415123456),
  (222, 4, 2207197814893898752), (228, 4, 2116743119064350464), (234, 4, 1766769176169841152),
  (240, 4, 2254186027988653824), (246, 4, 3363164713738973184), (252, 4, 3244856322061603328)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `11` in `field11Rows2`, with `96 ≤ a ≤ 252`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field11Rows2_all : field11Rows2.all (evenOpRowCheck 11) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
