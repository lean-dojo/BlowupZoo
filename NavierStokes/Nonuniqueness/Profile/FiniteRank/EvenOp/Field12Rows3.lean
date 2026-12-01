/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 12, rows 196 to 308

The node tests of the tested `β` rows `196 ≤ a ≤ 308` of the stored even field 12 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 12 with `196 ≤ a ≤ 308`. -/
def field12Rows3 : List (ℕ × ℕ × ℕ) := [
  (196, 9, 1550448792228288768), (200, 9, 1728637192784786432), (204, 9, 1765546082817816064),
  (208, 9, 1819568135319503360), (212, 9, 1945626062751268608), (216, 9, 1892344667999432448),
  (220, 9, 1819059138444850944), (224, 9, 1642208964849695232), (228, 9, 1592269070622668544),
  (232, 9, 1962404975773515776), (236, 9, 2278053797011292416), (240, 9, 2363147922881479168),
  (244, 9, 2326144627157018112), (248, 9, 2164862201550821632), (252, 9, 2071423659424663296),
  (256, 9, 2053265108300300544), (260, 9, 2145446918381743616), (264, 3, 2417359853961473024),
  (268, 6, 2810643911232425984), (272, 6, 4171618114885859840), (276, 6, 4568686709415401472),
  (280, 6, 6240640965939490816), (284, 6, 8197902077835841536), (288, 6, 8975381044754187264),
  (292, 6, 8795529602308366336), (296, 6, 7654649973859879936), (300, 6, 5935431233359374336),
  (304, 6, 3885176621336862208), (308, 6, 2382071758288107520)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `12` in `field12Rows3`, with `196 ≤ a ≤ 308`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field12Rows3_all : field12Rows3.all (evenOpRowCheck 12) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
