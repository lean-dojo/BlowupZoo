/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 2, rows 564 to 606

The node tests of the tested `β` rows `564 ≤ a ≤ 606` of the stored even field 2 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 2 with `564 ≤ a ≤ 606`. -/
def field02Rows5 : List (ℕ × ℕ × ℕ) := [
  (564, 6, 592314571577), (570, 6, 328517238465), (576, 6, 193254449099), (582, 6, 130557420861),
  (588, 6, 107975480670), (594, 6, 102673268518), (600, 6, 100615952523), (606, 6, 100000015548)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `2` in `field02Rows5`, with `564 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field02Rows5_all : field02Rows5.all (evenOpRowCheck 2) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
