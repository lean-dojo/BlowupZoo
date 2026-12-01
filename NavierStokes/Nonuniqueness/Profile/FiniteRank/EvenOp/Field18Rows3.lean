/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 18, rows 270 to 420

The node tests of the tested `β` rows `270 ≤ a ≤ 420` of the stored even field 18 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 18 with `270 ≤ a ≤ 420`. -/
def field18Rows3 : List (ℕ × ℕ × ℕ) := [
  (270, 3, 2234282358591811328), (276, 3, 2457100066840016384), (282, 3, 3335617510998514176),
  (288, 1, 2300658208620331264), (294, 4, 2482372062694734336), (300, 4, 1520459736471982080),
  (306, 4, 921669244276505600), (312, 4, 402017896460950976), (318, 4, 192376594459091104),
  (324, 4, 103277850944577744), (330, 4, 67507022789026776), (336, 4, 50348515890510016),
  (342, 4, 37129921161936992), (348, 4, 26479534210830096), (354, 4, 18504198142097552),
  (360, 4, 12636279515140056), (366, 4, 8277425382408628), (372, 4, 5484738764111997),
  (378, 4, 3732079129027124), (384, 4, 2578550711330154), (390, 4, 1803084349999635),
  (396, 4, 1275953644833259), (402, 4, 910889709308904), (408, 4, 656355751246496),
  (414, 4, 475734943698312), (420, 4, 347527619810371)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `18` in `field18Rows3`, with `270 ≤ a ≤ 420`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field18Rows3_all : field18Rows3.all (evenOpRowCheck 18) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
