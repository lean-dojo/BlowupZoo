/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 4, rows 606 to 606

The node tests of the tested `β` rows `606 ≤ a ≤ 606` of the stored even field 4 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 4 with `606 ≤ a ≤ 606`. -/
def field04Rows7 : List (ℕ × ℕ × ℕ) := [
  (606, 6, 100000041332)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `4` in `field04Rows7`, with `606 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field04Rows7_all : field04Rows7.all (evenOpRowCheck 4) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
