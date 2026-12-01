/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 18, rows 588 to 606

The node tests of the tested `β` rows `588 ≤ a ≤ 606` of the stored even field 18 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 18 with `588 ≤ a ≤ 606`. -/
def field18Rows5 : List (ℕ × ℕ × ℕ) := [
  (588, 4, 103686474444), (594, 4, 101515571227), (600, 4, 100366923346), (606, 4, 100000030340)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `18` in `field18Rows5`, with `588 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field18Rows5_all : field18Rows5.all (evenOpRowCheck 18) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
