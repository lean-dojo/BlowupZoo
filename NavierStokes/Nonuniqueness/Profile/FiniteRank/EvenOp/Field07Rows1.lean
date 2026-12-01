/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 7, rows 0 to 57

The node tests of the tested `β` rows `0 ≤ a ≤ 57` of the stored even field 7 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 7 with `0 ≤ a ≤ 57`. -/
def field07Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 2, 25614543398735513600), (2, 2, 25553563327646861312), (4, 2, 25370425371981953024),
  (6, 2, 25065983662782650368), (8, 2, 24642731048973608960), (10, 2, 24103969553400875008),
  (12, 2, 23454055937093785600), (14, 2, 22701325484073072640), (16, 2, 22048697647726098432),
  (18, 2, 21580237798837737472), (20, 2, 21246164729262815232), (22, 2, 21005080962793027584),
  (24, 2, 20826185655451805696), (27, 4, 20626239615353735168), (30, 4, 20466121032779646976),
  (33, 4, 20313313134236727296), (36, 4, 20145242912176711680), (39, 4, 19938540603477411840),
  (42, 4, 19687594049457842176), (45, 4, 19358117631564081152), (48, 2, 18951318038674700288),
  (51, 6, 18436601078143875072), (54, 6, 17823823522804131840), (57, 6, 17107197031564720128)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `7` in `field07Rows1`, with `0 ≤ a ≤ 57`, satisfies
the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`. -/
theorem field07Rows1_all : field07Rows1.all (evenOpRowCheck 7) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
