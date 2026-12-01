/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 3, rows 273 to 364

The node tests of the tested `β` rows `273 ≤ a ≤ 364` of the stored even field 3 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 3 with `273 ≤ a ≤ 364`. -/
def field03Rows4 : List (ℕ × ℕ × ℕ) := [
  (273, 3, 9193983546502937600), (276, 3, 10339951477475074048), (279, 3, 11619159115569489920),
  (282, 3, 12904504486993639424), (285, 3, 13920399377751359488), (288, 3, 14171172469721921536),
  (291, 3, 13332284461878212608), (294, 3, 11519120842843236352), (297, 3, 9094962292027844608),
  (300, 3, 6676665782349887488), (303, 3, 4723138253255052288), (306, 3, 3314277896319611392),
  (309, 3, 2278764236278326272), (312, 3, 1575467034750189312), (316, 6, 986588378284651904),
  (320, 6, 635663103738809728), (324, 6, 419813765992744064), (328, 6, 282978864673084960),
  (332, 6, 194099993886674816), (336, 6, 135137755010280992), (340, 6, 95280415847979552),
  (344, 6, 67900554340857480), (348, 6, 48789483360809608), (352, 6, 35259591316617072),
  (356, 6, 25558981570673164), (360, 6, 18537365316280516), (364, 6, 13441539565871934)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `3` in `field03Rows4`, with `273 ≤ a ≤ 364`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field03Rows4_all : field03Rows4.all (evenOpRowCheck 3) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
