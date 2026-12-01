/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 14, rows 564 to 606

The node tests of the tested `β` rows `564 ≤ a ≤ 606` of the stored even field 14 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 14 with `564 ≤ a ≤ 606`. -/
def field14Rows5 : List (ℕ × ℕ × ℕ) := [
  (564, 4, 229891340733), (570, 4, 157449807978), (576, 4, 123089722349), (582, 4, 110019284905),
  (588, 4, 104622246312), (594, 4, 102233582104), (600, 4, 100724473697), (606, 4, 100000041960)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `14` in `field14Rows5`, with `564 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field14Rows5_all : field14Rows5.all (evenOpRowCheck 14) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
