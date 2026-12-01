/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 1, rows 456 to 560

The node tests of the tested `β` rows `456 ≤ a ≤ 560` of the stored even field 1 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 1 with `456 ≤ a ≤ 560`. -/
def field01Rows6 : List (ℕ × ℕ × ℕ) := [
  (456, 4, 859020161376523), (460, 4, 707511483506382), (464, 4, 581719997368230),
  (468, 4, 477444830001881), (472, 4, 390933457937084), (476, 4, 319347878348606),
  (480, 4, 260082012377150), (484, 4, 211192094073752), (488, 4, 170880757448993),
  (492, 4, 137718249932342), (496, 4, 110514042030351), (500, 4, 88226548203733),
  (504, 4, 70081435460482), (508, 4, 55320922634530), (512, 4, 43529530197873),
  (516, 4, 35899880884221), (520, 4, 29271289103635), (524, 4, 23813005957662),
  (528, 4, 18910377376074), (532, 4, 14874680375396), (536, 4, 11480650731390),
  (540, 4, 8732686992930), (544, 4, 6507285018739), (548, 4, 4784927613152),
  (552, 4, 3433668042161), (556, 4, 2386224464823), (560, 4, 1633860703872)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `1` in `field01Rows6`, with `456 ≤ a ≤ 560`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field01Rows6_all : field01Rows6.all (evenOpRowCheck 1) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
