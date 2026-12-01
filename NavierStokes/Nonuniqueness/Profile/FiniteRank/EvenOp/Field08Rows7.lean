/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 8, rows 603 to 606

The node tests of the tested `β` rows `603 ≤ a ≤ 606` of the stored even field 8 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 8 with `603 ≤ a ≤ 606`. -/
def field08Rows7 : List (ℕ × ℕ × ℕ) := [
  (603, 9, 100134191212), (606, 9, 100000052171)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `8` in `field08Rows7`, with `603 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field08Rows7_all : field08Rows7.all (evenOpRowCheck 8) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
