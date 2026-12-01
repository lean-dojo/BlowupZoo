/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 9, rows 552 to 606

The node tests of the tested `β` rows `552 ≤ a ≤ 606` of the stored even field 9 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 9 with `552 ≤ a ≤ 606`. -/
def field09Rows6 : List (ℕ × ℕ × ℕ) := [
  (552, 12, 387766873699), (556, 12, 304687585129), (560, 12, 236926248729),
  (564, 12, 193066684008), (568, 12, 158137207137), (572, 12, 133607214962),
  (576, 12, 118238698686), (580, 12, 110704568994), (584, 12, 107517015359),
  (588, 12, 104176104370), (592, 12, 103122482548), (596, 12, 101813217824),
  (600, 12, 100447309622), (603, 12, 100101401011), (606, 12, 100000038926)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `9` in `field09Rows6`, with `552 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field09Rows6_all : field09Rows6.all (evenOpRowCheck 9) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
