/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 0, rows 289 to 305

The node tests of the tested `β` rows `289 ≤ a ≤ 305` of the stored even field 0 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 0 with `289 ≤ a ≤ 305`. -/
def field00Rows5 : List (ℕ × ℕ × ℕ) := [
  (289, 1, 138861061581974005760), (290, 1, 137759980194196236288),
  (291, 1, 135425145426167883776), (292, 1, 131871563709332711424),
  (293, 1, 127101951986396194816), (294, 1, 121383328524708947968),
  (295, 1, 114787994300048304128), (296, 1, 107520596969465407488), (297, 1, 99819353354822133760),
  (298, 1, 91919643725832071168), (299, 1, 84040683997591382016), (300, 1, 76373570659637225472),
  (301, 1, 69072672548276905984), (302, 1, 62254095620103923712), (303, 1, 56006798752294348800),
  (304, 1, 50352929131592345600), (305, 1, 45331645347019769856)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `0` in `field00Rows5`, with `289 ≤ a ≤ 305`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field00Rows5_all : field00Rows5.all (evenOpRowCheck 0) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
