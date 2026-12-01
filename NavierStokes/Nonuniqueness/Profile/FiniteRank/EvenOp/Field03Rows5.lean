/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 3, rows 368 to 480

The node tests of the tested `β` rows `368 ≤ a ≤ 480` of the stored even field 3 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 3 with `368 ≤ a ≤ 480`. -/
def field03Rows5 : List (ℕ × ℕ × ℕ) := [
  (368, 6, 10295943661324762), (372, 6, 8136948191457791), (376, 6, 6499338594315006),
  (380, 6, 5240037619246494), (384, 6, 4261660236265205), (388, 6, 3491311897639956),
  (392, 6, 2879379455977120), (396, 6, 2524597373367944), (400, 6, 2240963217601195),
  (404, 6, 1996622215061147), (408, 6, 1782045242948154), (412, 6, 1593804668930504),
  (416, 6, 1425136308257559), (420, 6, 1270351299558894), (424, 6, 1130384540430756),
  (428, 6, 1002571058178412), (432, 6, 887145812083298), (436, 6, 782460259375567),
  (440, 6, 688012047770227), (444, 6, 603101439071800), (448, 6, 526867048982517),
  (452, 6, 458777219779740), (456, 6, 398248914059258), (460, 6, 344475132648107),
  (464, 6, 296374429481415), (468, 6, 254259333348109), (472, 6, 217335021574463),
  (476, 6, 184760011553574), (480, 6, 156243160491281)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `3` in `field03Rows5`, with `368 ≤ a ≤ 480`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field03Rows5_all : field03Rows5.all (evenOpRowCheck 3) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
