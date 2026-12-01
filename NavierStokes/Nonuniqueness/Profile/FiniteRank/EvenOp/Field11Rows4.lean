/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 11, rows 426 to 594

The node tests of the tested `β` rows `426 ≤ a ≤ 594` of the stored even field 11 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 11 with `426 ≤ a ≤ 594`. -/
def field11Rows4 : List (ℕ × ℕ × ℕ) := [
  (426, 6, 427922649676163), (432, 6, 307221229470049), (438, 6, 220514102359947),
  (444, 6, 157858385629306), (450, 6, 112786586251134), (456, 6, 80182803863013),
  (462, 6, 56843622585575), (468, 6, 40035365537923), (474, 6, 28007309807914),
  (480, 6, 19488267990231), (486, 6, 13427852521378), (492, 6, 9184980732189),
  (498, 6, 6210118229121), (504, 6, 4166134369011), (510, 6, 2759475081181),
  (516, 6, 1809692078131), (522, 6, 1177222744944), (528, 6, 764414898894), (534, 6, 499161787812),
  (540, 6, 333676930011), (546, 6, 231437975618), (552, 6, 172352916707), (558, 6, 136126503737),
  (564, 6, 125237300464), (570, 6, 115747713580), (576, 6, 107013192741), (582, 6, 105663251532),
  (588, 6, 104130977689), (594, 6, 101413989715)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `11` in `field11Rows4`, with `426 ≤ a ≤ 594`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field11Rows4_all : field11Rows4.all (evenOpRowCheck 11) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
