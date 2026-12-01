/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 11, rows 258 to 420

The node tests of the tested `β` rows `258 ≤ a ≤ 420` of the stored even field 11 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 11 with `258 ≤ a ≤ 420`. -/
def field11Rows3 : List (ℕ × ℕ × ℕ) := [
  (258, 4, 2427842813527731200), (264, 4, 3421765950260806144), (270, 4, 4545650684696358912),
  (276, 4, 4110291940635966464), (282, 4, 4746494203043826688), (288, 4, 4924461448476014592),
  (294, 4, 3978608865562310656), (300, 4, 2406315610447802368), (306, 4, 1084761801812136192),
  (312, 2, 511128763343715968), (318, 6, 226856302669878560), (324, 6, 153988838859289248),
  (330, 6, 118129065617616864), (336, 6, 87648594484082320), (342, 6, 62841544909727848),
  (348, 6, 44185861060283280), (354, 6, 30929748706094500), (360, 6, 21146438491173332),
  (366, 6, 14168698858483050), (372, 6, 9570230049022004), (378, 6, 6589074175213645),
  (384, 6, 4587182740611918), (390, 6, 3222897054933852), (396, 6, 2279847369035970),
  (402, 6, 1622128269678510), (408, 6, 1158354014127979), (414, 6, 830136088618468),
  (420, 6, 595625018552082)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `11` in `field11Rows3`, with `258 ≤ a ≤ 420`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field11Rows3_all : field11Rows3.all (evenOpRowCheck 11) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
