/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 15, rows 276 to 450

The node tests of the tested `β` rows `276 ≤ a ≤ 450` of the stored even field 15 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 15 with `276 ≤ a ≤ 450`. -/
def field15Rows3 : List (ℕ × ℕ × ℕ) := [
  (276, 6, 2682924429011458048), (282, 6, 2276601986932035328), (288, 3, 2019802928199665408),
  (294, 9, 2104489736695617024), (300, 9, 2044218443546183168), (306, 9, 1557807694546180352),
  (312, 9, 1031274672841575808), (318, 9, 649131857940733824), (324, 9, 404468616581530688),
  (330, 9, 252171946243402176), (336, 9, 157958023797421536), (342, 9, 99728027680742656),
  (348, 9, 63882683477900968), (354, 9, 41237654810915424), (360, 9, 26469462697885752),
  (366, 9, 16954426232219440), (372, 9, 11003821645214062), (378, 9, 7308314776115687),
  (384, 9, 4941793658226155), (390, 9, 3393911938388499), (396, 9, 2362488794551914),
  (402, 9, 1664215108380160), (408, 9, 1184386732982242), (414, 9, 850391366564152),
  (420, 9, 615372955796622), (426, 9, 448015622517576), (432, 9, 328027030593733),
  (438, 9, 241069935438562), (444, 9, 177800770826706), (450, 9, 131298482805583)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `15` in `field15Rows3`, with `276 ≤ a ≤ 450`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field15Rows3_all : field15Rows3.all (evenOpRowCheck 15) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
