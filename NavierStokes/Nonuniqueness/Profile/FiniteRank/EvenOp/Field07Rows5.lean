/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 7, rows 404 to 516

The node tests of the tested `β` rows `404 ≤ a ≤ 516` of the stored even field 7 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 7 with `404 ≤ a ≤ 516`. -/
def field07Rows5 : List (ℕ × ℕ × ℕ) := [
  (404, 6, 618390867572273), (408, 6, 533018923726860), (412, 6, 461322247930954),
  (416, 6, 398402740774371), (420, 6, 346492415696613), (424, 6, 301258166672439),
  (428, 6, 262299181147090), (432, 6, 229578680118288), (436, 6, 200466328019257),
  (440, 6, 175655661619331), (444, 6, 153748915119154), (448, 6, 134636777668445),
  (452, 6, 118289770922393), (456, 6, 104082704364529), (460, 6, 91277112723442),
  (464, 6, 79889026364685), (468, 6, 69541054852305), (472, 6, 60382345502376),
  (476, 6, 52033253984479), (480, 6, 44739531673641), (484, 6, 38262413426479),
  (488, 6, 32484631537771), (492, 6, 27404213788984), (496, 6, 22984480245897),
  (500, 6, 19147339565324), (504, 6, 15901831081899), (508, 6, 13060186349521),
  (512, 6, 10606486717704), (516, 6, 8608772268047)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `7` in `field07Rows5`, with `404 ≤ a ≤ 516`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field07Rows5_all : field07Rows5.all (evenOpRowCheck 7) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
