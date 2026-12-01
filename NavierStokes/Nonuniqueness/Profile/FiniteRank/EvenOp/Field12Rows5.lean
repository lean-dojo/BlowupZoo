/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 12, rows 432 to 548

The node tests of the tested `β` rows `432 ≤ a ≤ 548` of the stored even field 12 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 12 with `432 ≤ a ≤ 548`. -/
def field12Rows5 : List (ℕ × ℕ × ℕ) := [
  (432, 9, 314281292492454), (436, 9, 274089606580420), (440, 9, 238324466113895),
  (444, 9, 207283572081372), (448, 9, 178943551948867), (452, 9, 154651061910886),
  (456, 9, 132821406693494), (460, 9, 113923340867831), (464, 9, 97129085886307),
  (468, 9, 82577779155470), (472, 9, 69980912021721), (476, 9, 59003203075275),
  (480, 9, 49528377343966), (484, 9, 41475664402511), (488, 9, 34468024853321),
  (492, 9, 28570811032458), (496, 9, 23435977984159), (500, 9, 19133278343232),
  (504, 9, 15507170646247), (508, 9, 12603979949199), (512, 9, 10083437899947),
  (516, 9, 7983369299909), (520, 9, 6279900004397), (524, 9, 4966035848081),
  (528, 9, 3838063994097), (532, 9, 2942726184248), (536, 9, 2190727412913),
  (540, 9, 1641134819223), (544, 9, 1227807840863), (548, 9, 892878055132)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `12` in `field12Rows5`, with `432 ≤ a ≤ 548`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field12Rows5_all : field12Rows5.all (evenOpRowCheck 12) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
