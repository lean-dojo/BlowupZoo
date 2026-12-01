/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 9, rows 188 to 304

The node tests of the tested `β` rows `188 ≤ a ≤ 304` of the stored even field 9 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 9 with `188 ≤ a ≤ 304`. -/
def field09Rows3 : List (ℕ × ℕ × ℕ) := [
  (188, 12, 1760074070606607360), (192, 3, 1679137369356814592), (196, 9, 1624321838373121792),
  (200, 9, 1620019460942626816), (204, 9, 1646337447344839168), (208, 9, 1760219171213097216),
  (212, 9, 2072883895503045120), (216, 9, 2304760330332616960), (220, 9, 2572669421940408832),
  (224, 9, 2737221924496648192), (228, 9, 2760325845730226176), (232, 9, 2763009114685701632),
  (236, 9, 2523444463909787136), (240, 9, 2329023523584456192), (244, 9, 2323425667710803456),
  (248, 9, 2548713809524044800), (252, 9, 2458343654105271296), (256, 9, 2236861033377582848),
  (260, 9, 1736785928747673088), (264, 9, 1960253684690042368), (268, 9, 3112908261681445376),
  (272, 9, 4565947514132640256), (276, 9, 4863713242251901952), (280, 9, 5408978038094486528),
  (284, 9, 7131340443568007168), (288, 9, 7848593026988108800), (292, 9, 8018882460448116736),
  (296, 9, 7363658475108814848), (300, 9, 5850447152552208384), (304, 9, 4144371904238111744)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `9` in `field09Rows3`, with `188 ≤ a ≤ 304`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field09Rows3_all : field09Rows3.all (evenOpRowCheck 9) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
