/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 8, rows 273 to 372

The node tests of the tested `β` rows `273 ≤ a ≤ 372` of the stored even field 8 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 8 with `273 ≤ a ≤ 372`. -/
def field08Rows4 : List (ℕ × ℕ × ℕ) := [
  (273, 6, 7776032868940597248), (276, 6, 9611228174607202304), (279, 6, 11576305595864248320),
  (282, 6, 13264833659497070592), (285, 6, 13915780275703533568), (288, 6, 14197853546630139904),
  (291, 6, 13745265774515249152), (294, 6, 12935396804877545472), (297, 6, 11093954722973407232),
  (300, 6, 8770644337857162240), (303, 6, 6392964405481408512), (306, 6, 4522324026870745600),
  (309, 6, 3195984163952760832), (312, 6, 2264674631800882176), (316, 6, 1461918706140056576),
  (320, 6, 960290124064222976), (324, 6, 642096187697752832), (328, 6, 436317876332074240),
  (332, 6, 300779158397776384), (336, 6, 210045730823093600), (340, 6, 148458644614900704),
  (344, 6, 106130147670948368), (348, 6, 76660297319713712), (352, 6, 55891814974610576),
  (356, 6, 41105409604940928), (360, 6, 30484713540996924), (364, 6, 22794257856273624),
  (368, 6, 17193875070552274), (372, 6, 13081493473707294)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `8` in `field08Rows4`, with `273 ≤ a ≤ 372`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field08Rows4_all : field08Rows4.all (evenOpRowCheck 8) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
