/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 13, rows 0 to 168

The node tests of the tested `β` rows `0 ≤ a ≤ 168` of the stored even field 13 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 13 with `0 ≤ a ≤ 168`. -/
def field13Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 6, 6956589393422724096), (6, 6, 6592677068965548032), (12, 6, 5638472809299250176),
  (18, 6, 4890047119504724992), (24, 6, 4197051515653623808), (30, 6, 3469842476042859520),
  (36, 6, 3209664548502545408), (42, 6, 2893522084783466496), (48, 3, 2461989727833181184),
  (54, 9, 2064840470776590848), (60, 9, 1855561145298275328), (66, 9, 1909383369442614016),
  (72, 9, 2278636838984475904), (78, 9, 2402379420332563968), (84, 9, 2235260708952172288),
  (90, 9, 1878606923255221504), (96, 9, 1414001819457559040), (102, 9, 1059977349024988928),
  (108, 9, 1081364669519550208), (114, 9, 1030226698552964096), (120, 9, 996962622397130624),
  (126, 9, 1226440637719563776), (132, 9, 1438203740979614976), (138, 9, 1705885704195410944),
  (144, 9, 1970588078342113024), (150, 9, 2190890583072231424), (156, 9, 2331607983387096576),
  (162, 9, 2402112413187539456), (168, 9, 2484992944004685312)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `13` in `field13Rows1`, with `0 ≤ a ≤ 168`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field13Rows1_all : field13Rows1.all (evenOpRowCheck 13) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
