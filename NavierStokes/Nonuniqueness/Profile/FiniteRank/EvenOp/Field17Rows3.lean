/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 17, rows 472 to 606

The node tests of the tested `β` rows `472 ≤ a ≤ 606` of the stored even field 17 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 17 with `472 ≤ a ≤ 606`. -/
def field17Rows3 : List (ℕ × ℕ × ℕ) := [
  (472, 9, 7293188108655), (480, 9, 5043273034026), (488, 9, 3406505304393),
  (496, 9, 2273706179006), (504, 9, 1512392382182), (512, 9, 968345876341), (520, 9, 636196098407),
  (528, 9, 417561135060), (536, 9, 276500305616), (544, 9, 201643203085), (552, 9, 167506653346),
  (560, 9, 123410154340), (568, 9, 115076323802), (576, 9, 109570405173), (584, 9, 105061603895),
  (592, 9, 102130664894), (600, 3, 100500634224), (606, 12, 100000008806)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `17` in `field17Rows3`, with `472 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field17Rows3_all : field17Rows3.all (evenOpRowCheck 17) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
