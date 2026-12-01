/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 18, rows 426 to 582

The node tests of the tested `β` rows `426 ≤ a ≤ 582` of the stored even field 18 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 18 with `426 ≤ a ≤ 582`. -/
def field18Rows4 : List (ℕ × ℕ × ℕ) := [
  (426, 4, 254650152101726), (432, 4, 187738317509812), (438, 4, 138570629812350),
  (444, 4, 102705965103619), (450, 4, 76051731617338), (456, 4, 56451186077600),
  (462, 4, 41792848309042), (468, 4, 30958330129811), (474, 4, 22780962705404),
  (480, 4, 16767595795777), (486, 4, 12235045813218), (492, 4, 8895652946650),
  (498, 4, 6511012233403), (504, 4, 4960031505355), (510, 4, 3768383786377),
  (516, 4, 2869644781526), (522, 4, 2045253918826), (528, 4, 1463536414459),
  (534, 4, 1027810190641), (540, 4, 719632533199), (546, 4, 482973400591), (552, 4, 336400678086),
  (558, 4, 230160792037), (564, 4, 170711680910), (570, 4, 134616116470), (576, 4, 114842147712),
  (582, 4, 106065051884)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `18` in `field18Rows4`, with `426 ≤ a ≤ 582`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field18Rows4_all : field18Rows4.all (evenOpRowCheck 18) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
