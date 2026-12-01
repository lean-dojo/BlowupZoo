/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 10, rows 90 to 264

The node tests of the tested `β` rows `90 ≤ a ≤ 264` of the stored even field 10 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 10 with `90 ≤ a ≤ 264`. -/
def field10Rows2 : List (ℕ × ℕ × ℕ) := [
  (90, 6, 6779513048676298752), (96, 6, 6647503185677770752), (102, 6, 5916701715098274816),
  (108, 6, 4714473666854956032), (114, 6, 3238454708383599616), (120, 3, 3396420787006310400),
  (126, 9, 3428119760240151040), (132, 9, 3175679032783218176), (138, 9, 2833673061299145728),
  (144, 9, 2475159649462549504), (150, 9, 2003934625699931648), (156, 9, 1977894221966707200),
  (162, 9, 2072839163943042560), (168, 9, 1994313353318160640), (174, 9, 1792813702733029376),
  (180, 9, 1797649622512819968), (186, 9, 1862511712995032832), (192, 9, 1720062806941334272),
  (198, 9, 1788142305742785280), (204, 9, 1965357631708446464), (210, 9, 2155452510953818112),
  (216, 9, 1967336144885057280), (222, 9, 1831467902409523712), (228, 9, 2253139574741539072),
  (234, 9, 2878424958169513984), (240, 9, 3529079871189591552), (246, 9, 3119150794370555392),
  (252, 9, 2743204461771039232), (258, 9, 3223644873990645760), (264, 9, 3333820014139043328)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `10` in `field10Rows2`, with `90 ≤ a ≤ 264`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field10Rows2_all : field10Rows2.all (evenOpRowCheck 10) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
