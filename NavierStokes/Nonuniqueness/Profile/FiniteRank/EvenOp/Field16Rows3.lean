/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 16, rows 264 to 426

The node tests of the tested `β` rows `264 ≤ a ≤ 426` of the stored even field 16 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 16 with `264 ≤ a ≤ 426`. -/
def field16Rows3 : List (ℕ × ℕ × ℕ) := [
  (264, 4, 3193773790296148480), (270, 4, 2693135812218296320), (276, 4, 3177524692845195264),
  (282, 4, 3046980706074204160), (288, 2, 1670137063541629952), (294, 6, 1726729920539603200),
  (300, 6, 550811243904570560), (306, 6, 487612933104904448), (312, 6, 415235594334880704),
  (318, 6, 332546883996631360), (324, 6, 241163719516349696), (330, 6, 166743324117779712),
  (336, 6, 112987060949470944), (342, 6, 75500862280004400), (348, 6, 50036150550567048),
  (354, 6, 33282851300839104), (360, 6, 21810846857732420), (366, 6, 14068096481754772),
  (372, 6, 9177449961471422), (378, 6, 6135151295987366), (384, 6, 4172946382362190),
  (390, 6, 2879513908540033), (396, 6, 2013067743826357), (402, 6, 1422046931021639),
  (408, 6, 1014921044156214), (414, 6, 729557024931151), (420, 6, 528629367508315),
  (426, 6, 384794484107185)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `16` in `field16Rows3`, with `264 ≤ a ≤ 426`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field16Rows3_all : field16Rows3.all (evenOpRowCheck 16) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
