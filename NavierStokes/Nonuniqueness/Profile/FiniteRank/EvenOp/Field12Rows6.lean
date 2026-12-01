/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 12, rows 552 to 606

The node tests of the tested `β` rows `552 ≤ a ≤ 606` of the stored even field 12 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 12 with `552 ≤ a ≤ 606`. -/
def field12Rows6 : List (ℕ × ℕ × ℕ) := [
  (552, 9, 646599718991), (556, 9, 465429593605), (560, 9, 342945710445), (564, 9, 255757431632),
  (568, 9, 190446410071), (572, 9, 152568861495), (576, 9, 130304101182), (580, 9, 115342536808),
  (584, 9, 107868600107), (588, 9, 104864138187), (592, 9, 102216044153), (596, 9, 101765522426),
  (600, 3, 100509378444), (603, 12, 100149943251), (606, 12, 100000036743)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `12` in `field12Rows6`, with `552 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field12Rows6_all : field12Rows6.all (evenOpRowCheck 12) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
