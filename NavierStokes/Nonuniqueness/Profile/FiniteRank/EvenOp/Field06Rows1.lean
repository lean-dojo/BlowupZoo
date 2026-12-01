/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 6, rows 0 to 92

The node tests of the tested `β` rows `0 ≤ a ≤ 92` of the stored even field 6 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 6 with `0 ≤ a ≤ 92`. -/
def field06Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 4, 23327728133398960128), (3, 4, 23230265551825602560), (6, 4, 22937498717747595264),
  (9, 4, 22453044828711585792), (12, 4, 21783752834355734528), (15, 4, 20942923551600150528),
  (18, 4, 20278967916714272768), (21, 4, 19921011908357810176), (24, 4, 19752021664199247872),
  (28, 4, 19682824320424617984), (32, 4, 19682576890246400000), (36, 4, 19677884869465335808),
  (40, 4, 19609999158154463232), (44, 4, 19456734965573351424), (48, 4, 19171789411954178048),
  (52, 4, 18745778520855640064), (56, 4, 18168728329232515072), (60, 4, 17422395724642107392),
  (64, 4, 16547538323342661632), (68, 4, 15515428581859751936), (72, 1, 14398086523106336768),
  (76, 9, 13176743333150779392), (80, 9, 11843659400957652992), (84, 9, 10613448003047180288),
  (88, 9, 9319622794376998912), (92, 9, 8039503613407347712)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `6` in `field06Rows1`, with `0 ≤ a ≤ 92`, satisfies
the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`. -/
theorem field06Rows1_all : field06Rows1.all (evenOpRowCheck 6) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
