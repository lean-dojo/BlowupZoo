/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 3, rows 600 to 606

The node tests of the tested `β` rows `600 ≤ a ≤ 606` of the stored even field 3 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 3 with `600 ≤ a ≤ 606`. -/
def field03Rows7 : List (ℕ × ℕ × ℕ) := [
  (600, 6, 100568541883), (603, 6, 100176354114), (606, 6, 100000020164)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `3` in `field03Rows7`, with `600 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field03Rows7_all : field03Rows7.all (evenOpRowCheck 3) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
