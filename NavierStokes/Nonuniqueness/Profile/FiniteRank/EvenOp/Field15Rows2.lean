/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 15, rows 102 to 270

The node tests of the tested `β` rows `102 ≤ a ≤ 270` of the stored even field 15 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 15 with `102 ≤ a ≤ 270`. -/
def field15Rows2 : List (ℕ × ℕ × ℕ) := [
  (102, 6, 3125678190599675904), (108, 6, 2336826917153172480), (114, 6, 1821932995938436864),
  (120, 3, 2507597603041498112), (126, 9, 2672386049951723520), (132, 9, 1924521975977577728),
  (138, 9, 1410897876676305664), (144, 9, 1471030695135074816), (150, 9, 1906332704255256576),
  (156, 9, 2033191248743694848), (162, 9, 1482052576777081088), (168, 9, 1159777720106212608),
  (174, 9, 1448356602621051136), (180, 9, 1737271866418574848), (186, 9, 1787567882263876352),
  (192, 9, 1505116002327832064), (198, 9, 1449295588224758528), (204, 9, 1624020068939145472),
  (210, 9, 1867950439684762368), (216, 9, 1878686100040952576), (222, 9, 1418596533653088768),
  (228, 9, 1679258867281686272), (234, 9, 2530586031815808000), (240, 3, 2348996025109618688),
  (246, 6, 1970518979728401664), (252, 6, 2989462242676178944), (258, 6, 3473869989154560000),
  (264, 6, 2528067879669855232), (270, 6, 2795806276708884992)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `15` in `field15Rows2`, with `102 ≤ a ≤ 270`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field15Rows2_all : field15Rows2.all (evenOpRowCheck 15) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
