/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 14, rows 402 to 558

The node tests of the tested `β` rows `402 ≤ a ≤ 558` of the stored even field 14 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 14 with `402 ≤ a ≤ 558`. -/
def field14Rows4 : List (ℕ × ℕ × ℕ) := [
  (402, 4, 1376175553446226), (408, 4, 977440022667072), (414, 4, 702342607942640),
  (420, 4, 509144373692162), (426, 4, 372454664079490), (432, 4, 274101142010763),
  (438, 4, 203066928716897), (444, 4, 150990298647784), (450, 4, 112706057593070),
  (456, 4, 84214456831639), (462, 4, 62954766367324), (468, 4, 47014202139990),
  (474, 4, 36866613719558), (480, 4, 29147250713529), (486, 4, 22722005142143),
  (492, 4, 17502179878751), (498, 4, 13431011301368), (504, 4, 10109224635541),
  (510, 4, 7518135060035), (516, 4, 5485339987483), (522, 4, 3894587101123),
  (528, 4, 2766854832031), (534, 4, 1893988849212), (540, 4, 1261010898348),
  (546, 4, 816402787693), (552, 4, 530292917461), (558, 4, 338160267718)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `14` in `field14Rows4`, with `402 ≤ a ≤ 558`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field14Rows4_all : field14Rows4.all (evenOpRowCheck 14) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
