/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 5, rows 450 to 606

The node tests of the tested `β` rows `450 ≤ a ≤ 606` of the stored even field 5 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 5 with `450 ≤ a ≤ 606`. -/
def field05Rows4 : List (ℕ × ℕ × ℕ) := [
  (450, 6, 440236342214601), (456, 6, 326770885172271), (462, 6, 241970338193405),
  (468, 6, 178471312338138), (474, 6, 131042133278740), (480, 6, 95661421845969),
  (486, 6, 69388420937083), (492, 6, 49880985593394), (498, 6, 35552304520645),
  (504, 6, 25060379049527), (510, 6, 17448341293867), (516, 6, 11960028277864),
  (522, 6, 8278319762798), (528, 6, 5997844405857), (534, 6, 4212393326545),
  (540, 6, 2863886314929), (546, 6, 1869478651534), (552, 6, 1177027520447),
  (558, 6, 713898452224), (564, 6, 422627167579), (570, 6, 251243329168), (576, 6, 161972384076),
  (582, 6, 120870662213), (588, 6, 106614167472), (594, 6, 102153348505), (600, 6, 100756958025),
  (606, 6, 100000034105)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `5` in `field05Rows4`, with `450 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field05Rows4_all : field05Rows4.all (evenOpRowCheck 5) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
