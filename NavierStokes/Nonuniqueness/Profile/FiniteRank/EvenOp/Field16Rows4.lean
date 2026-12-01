/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 16, rows 432 to 600

The node tests of the tested `β` rows `432 ≤ a ≤ 600` of the stored even field 16 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 16 with `432 ≤ a ≤ 600`. -/
def field16Rows4 : List (ℕ × ℕ × ℕ) := [
  (432, 6, 281765091756895), (438, 6, 206722815338727), (444, 6, 152420741871668),
  (450, 6, 112258599003925), (456, 6, 82926001851210), (462, 6, 61092070430040),
  (468, 6, 45041072226533), (474, 6, 33062122343577), (480, 6, 24220519938565),
  (486, 6, 17606733926610), (492, 6, 12741217389515), (498, 6, 9129618844940),
  (504, 6, 6681176009204), (510, 6, 5077412230254), (516, 6, 3781436721911),
  (522, 6, 2756986441906), (528, 6, 1967990378314), (534, 6, 1385544280552),
  (540, 6, 946209874751), (546, 6, 633473166457), (552, 6, 445067172577), (558, 6, 281332152459),
  (564, 6, 193342262253), (570, 6, 143683009400), (576, 6, 118229805341), (582, 6, 106454012231),
  (588, 6, 102659300547), (594, 6, 101387319367), (600, 6, 100414874982)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `16` in `field16Rows4`, with `432 ≤ a ≤ 600`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field16Rows4_all : field16Rows4.all (evenOpRowCheck 16) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
