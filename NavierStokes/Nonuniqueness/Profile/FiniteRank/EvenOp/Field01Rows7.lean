/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 1, rows 564 to 606

The node tests of the tested `β` rows `564 ≤ a ≤ 606` of the stored even field 1 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 1 with `564 ≤ a ≤ 606`. -/
def field01Rows7 : List (ℕ × ℕ × ℕ) := [
  (564, 4, 1082972196591), (568, 4, 702067607873), (572, 4, 446334928835), (576, 4, 286516265388),
  (580, 4, 195224322731), (584, 4, 141308904384), (588, 4, 115929037632), (592, 4, 108459729831),
  (596, 4, 102982495156), (600, 2, 100975824847), (603, 6, 100289532457), (606, 6, 100000034127)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `1` in `field01Rows7`, with `564 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field01Rows7_all : field01Rows7.all (evenOpRowCheck 1) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
