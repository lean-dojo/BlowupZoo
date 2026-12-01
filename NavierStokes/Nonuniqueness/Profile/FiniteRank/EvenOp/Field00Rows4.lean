/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 0, rows 272 to 288

The node tests of the tested `β` rows `272 ≤ a ≤ 288` of the stored even field 0 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 0 with `272 ≤ a ≤ 288`. -/
def field00Rows4 : List (ℕ × ℕ × ℕ) := [
  (272, 1, 73021405678163421184), (273, 1, 76613278792577411072), (274, 1, 80105167341066119168),
  (275, 1, 83431702448815810560), (276, 1, 86558760701774522368), (277, 1, 89467330501359790080),
  (278, 1, 92148801364790929408), (279, 1, 95091979516935055360), (280, 1, 102193842003374090240),
  (281, 1, 109119273899220477952), (282, 1, 115753691234392598528),
  (283, 1, 121827973890889639936), (284, 1, 127163209734940502016),
  (285, 1, 131664487485521274880), (286, 1, 135153981196337997824),
  (287, 1, 137543614005775755264), (288, 1, 138800272050056472576)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `0` in `field00Rows4`, with `272 ≤ a ≤ 288`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field00Rows4_all : field00Rows4.all (evenOpRowCheck 0) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
