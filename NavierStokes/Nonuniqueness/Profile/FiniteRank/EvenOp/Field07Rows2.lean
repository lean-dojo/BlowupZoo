/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 7, rows 60 to 168

The node tests of the tested `β` rows `60 ≤ a ≤ 168` of the stored even field 7 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 7 with `60 ≤ a ≤ 168`. -/
def field07Rows2 : List (ℕ × ℕ × ℕ) := [
  (60, 6, 16291123022792038400), (63, 6, 15384099211914442752), (66, 6, 14397966671688380416),
  (69, 6, 13347240566497122304), (72, 6, 12248708231590840320), (76, 6, 10742931687330310144),
  (80, 6, 9229749840439666688), (84, 6, 7794485150866189312), (88, 6, 6508199968450690048),
  (92, 6, 5608910682877427712), (96, 6, 4663110504070784000), (100, 6, 4384598283284686336),
  (104, 6, 4865089112420267008), (108, 6, 5264828089489953792), (112, 6, 5532919814250307584),
  (116, 6, 5674758565380379648), (120, 6, 5698958797683572736), (124, 6, 5611152289607168000),
  (128, 6, 5408157804056960000), (132, 6, 5075317390416690176), (136, 6, 4662573374262624256),
  (140, 6, 4165233125710148608), (144, 6, 3602679224897587712), (148, 6, 2990868923429943808),
  (152, 6, 2400875637088629760), (156, 6, 2477443423480806400), (160, 6, 2712898927879355904),
  (164, 6, 2829200892355486720), (168, 6, 2850758581455847424)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `7` in `field07Rows2`, with `60 ≤ a ≤ 168`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field07Rows2_all : field07Rows2.all (evenOpRowCheck 7) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
