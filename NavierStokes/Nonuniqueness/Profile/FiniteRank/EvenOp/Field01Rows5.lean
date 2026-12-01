/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 1, rows 348 to 452

The node tests of the tested `β` rows `348 ≤ a ≤ 452` of the stored even field 1 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 1 with `348 ≤ a ≤ 452`. -/
def field01Rows5 : List (ℕ × ℕ × ℕ) := [
  (348, 4, 233373353569718464), (352, 4, 181345336034916064), (356, 4, 141600105536253488),
  (360, 4, 111031248852471152), (364, 4, 87421436655285200), (368, 4, 69164709943145992),
  (372, 4, 55056045082193328), (376, 4, 44092150157596528), (380, 4, 35482702399725028),
  (384, 4, 28674897762326472), (388, 4, 23261264217791656), (392, 4, 18933484824210040),
  (396, 4, 15456874357742608), (400, 4, 12651697265593342), (404, 4, 10379720167497362),
  (408, 4, 8532243473503272), (412, 4, 7025206641851605), (416, 4, 5792652771225361),
  (420, 4, 4781654550924475), (424, 4, 3950625018048174), (428, 4, 3265919456825444),
  (432, 4, 2700915301187226), (436, 4, 2233893822966657), (440, 4, 1847603971199089),
  (444, 4, 1527457727564844), (448, 4, 1261993042105645), (452, 4, 1041782564339252)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `1` in `field01Rows5`, with `348 ≤ a ≤ 452`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field01Rows5_all : field01Rows5.all (evenOpRowCheck 1) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
