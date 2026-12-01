/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 8, rows 164 to 270

The node tests of the tested `β` rows `164 ≤ a ≤ 270` of the stored even field 8 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 8 with `164 ≤ a ≤ 270`. -/
def field08Rows3 : List (ℕ × ℕ × ℕ) := [
  (164, 6, 2088618582790788864), (168, 6, 2017393952573723136), (172, 6, 1925788934237049856),
  (176, 6, 1829922503411131648), (180, 6, 1769627391419614464), (184, 6, 1954321667971207680),
  (188, 6, 2150612290707997696), (192, 6, 2267548996279549440), (196, 6, 2351143939734599168),
  (200, 6, 2334651843698612736), (204, 6, 2212355849704326912), (208, 6, 1981228779189515008),
  (212, 6, 1813115929006087168), (216, 6, 1847302484857672960), (220, 6, 1815023867814700032),
  (224, 6, 1760129218756548608), (228, 6, 1831895363115997440), (232, 6, 2176477089738505728),
  (236, 6, 2904623903834795520), (240, 2, 3424709107783629824), (244, 4, 3541691171510037504),
  (248, 4, 3313238213856344576), (252, 4, 2976227077677874688), (256, 4, 3532273896770536448),
  (260, 4, 4803269787790341120), (264, 2, 6860359551380627456), (267, 6, 8138782829605170176),
  (270, 6, 8518043777793118208)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `8` in `field08Rows3`, with `164 ≤ a ≤ 270`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field08Rows3_all : field08Rows3.all (evenOpRowCheck 8) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
