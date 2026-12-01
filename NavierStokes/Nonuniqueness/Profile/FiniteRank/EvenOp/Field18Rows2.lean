/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 18, rows 120 to 264

The node tests of the tested `β` rows `120 ≤ a ≤ 264` of the stored even field 18 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 18 with `120 ≤ a ≤ 264`. -/
def field18Rows2 : List (ℕ × ℕ × ℕ) := [
  (120, 1, 2446298686727444480), (126, 4, 1775600081448104704), (132, 4, 2115368819017629952),
  (138, 4, 2142712375809329408), (144, 4, 1373728114032175104), (150, 4, 1069729456086427648),
  (156, 4, 1542399246771019008), (162, 4, 1686524465319876864), (168, 4, 1383800775920561408),
  (174, 4, 1543904559746185984), (180, 4, 1494034367762350080), (186, 4, 1423935349660429056),
  (192, 4, 1156113227564287232), (198, 4, 785161118231665408), (204, 4, 1186281857668828928),
  (210, 4, 1649107098791670272), (216, 4, 1545618532650027264), (222, 4, 1428060146653671168),
  (228, 4, 1867225207351470080), (234, 4, 2094637609474477824), (240, 4, 1288925262313139456),
  (246, 4, 1709241047370584320), (252, 4, 2025695817183905280), (258, 4, 1198426622385583360),
  (264, 1, 2492546401368535552)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `18` in `field18Rows2`, with `120 ≤ a ≤ 264`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field18Rows2_all : field18Rows2.all (evenOpRowCheck 18) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
