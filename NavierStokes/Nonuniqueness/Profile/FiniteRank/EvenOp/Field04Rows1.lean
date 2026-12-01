/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 4, rows 0 to 78

The node tests of the tested `β` rows `0 ≤ a ≤ 78` of the stored even field 4 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 4 with `0 ≤ a ≤ 78`. -/
def field04Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 4, 16030728789994354688), (3, 4, 15993560220218218496), (6, 4, 15880866154042671104),
  (9, 4, 15692978045953232896), (12, 4, 15431235327145498624), (15, 4, 15097810909868906496),
  (18, 4, 14729990073910046720), (21, 4, 14540963016289818624), (24, 4, 14511996342234210304),
  (27, 4, 14587402853796814848), (30, 4, 14726606642749616128), (33, 4, 14898412334415964160),
  (36, 4, 15087006043363876864), (39, 4, 15270489658207997952), (42, 4, 15436604558995425280),
  (45, 4, 15575113000619806720), (48, 4, 15677368574095300608), (51, 4, 15743318941206597632),
  (54, 4, 15762728635880077312), (57, 4, 15730578331288856576), (60, 4, 15642486175213127680),
  (63, 4, 15494325708068343808), (66, 4, 15301585531672662016), (69, 4, 15052730550175430656),
  (72, 2, 14743833346949085184), (75, 6, 14379153609991104512), (78, 6, 13961386166124695552)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `4` in `field04Rows1`, with `0 ≤ a ≤ 78`, satisfies
the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`. -/
theorem field04Rows1_all : field04Rows1.all (evenOpRowCheck 4) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
