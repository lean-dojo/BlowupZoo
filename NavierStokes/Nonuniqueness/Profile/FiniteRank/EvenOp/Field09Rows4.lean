/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 9, rows 308 to 424

The node tests of the tested `β` rows `308 ≤ a ≤ 424` of the stored even field 9 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 9 with `308 ≤ a ≤ 424`. -/
def field09Rows4 : List (ℕ × ℕ × ℕ) := [
  (308, 9, 2840755020289080832), (312, 3, 1932950792816505344), (316, 12, 1317779712166106880),
  (320, 12, 912316084845901824), (324, 12, 640825373194066944), (328, 12, 456118028148669248),
  (332, 12, 328750122113300928), (336, 12, 240640102145856608), (340, 12, 177512101358938176),
  (344, 12, 131809580811496944), (348, 12, 98453834006005936), (352, 12, 73920612639556000),
  (356, 12, 55734700091747928), (360, 12, 42177368024296104), (364, 12, 32044024935565020),
  (368, 12, 24461796828809536), (372, 12, 18791703740116512), (376, 12, 14532516404840288),
  (380, 12, 11304658413771838), (384, 12, 8839443477635936), (388, 12, 6943795740385485),
  (392, 12, 5476848775512687), (396, 12, 4335283268554931), (400, 12, 3442719438152398),
  (404, 12, 2741493957818072), (408, 12, 2188305872156969), (412, 12, 1750446933256140),
  (416, 12, 1402684489805519), (420, 12, 1125679812513165), (424, 12, 904487503816665)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `9` in `field09Rows4`, with `308 ≤ a ≤ 424`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field09Rows4_all : field09Rows4.all (evenOpRowCheck 9) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
