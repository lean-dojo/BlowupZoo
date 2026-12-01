/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 5, rows 282 to 444

The node tests of the tested `β` rows `282 ≤ a ≤ 444` of the stored even field 5 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 5 with `282 ≤ a ≤ 444`. -/
def field05Rows3 : List (ℕ × ℕ × ℕ) := [
  (282, 4, 6961305338203361280), (288, 4, 7894427284020838400), (294, 4, 6660220294847667200),
  (300, 4, 4365957250169670144), (306, 4, 2694947543441502208), (312, 2, 1579705704675815680),
  (318, 6, 948203568523753216), (324, 6, 589503270870582272), (330, 6, 377072942215394496),
  (336, 6, 247604119886459488), (342, 6, 165851354521917536), (348, 6, 112159395605778144),
  (354, 6, 76287007152713920), (360, 6, 52077158881536744), (366, 6, 35721203104199720),
  (372, 6, 24804687270096868), (378, 6, 17502873731010610), (384, 6, 12495241467575818),
  (390, 6, 9007227746495496), (396, 6, 6546087074599026), (402, 6, 4789501953845447),
  (408, 6, 3523568535948830), (414, 6, 2603561414303069), (420, 6, 1930082429577896),
  (426, 6, 1434256940465914), (432, 6, 1067376695508676), (438, 6, 794971051338317),
  (444, 6, 591819912226050)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `5` in `field05Rows3`, with `282 ≤ a ≤ 444`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field05Rows3_all : field05Rows3.all (evenOpRowCheck 5) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
