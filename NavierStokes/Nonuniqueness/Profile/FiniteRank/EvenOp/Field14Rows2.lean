/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 14, rows 96 to 246

The node tests of the tested `β` rows `96 ≤ a ≤ 246` of the stored even field 14 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 14 with `96 ≤ a ≤ 246`. -/
def field14Rows2 : List (ℕ × ℕ × ℕ) := [
  (96, 2, 3617036752490068992), (102, 4, 3775821093884999680), (108, 4, 3210974016906304000),
  (114, 4, 2688722151871259648), (120, 4, 2055076557684749568), (126, 4, 2054438820343065088),
  (132, 4, 2562555885279252992), (138, 4, 2298682341221427712), (144, 4, 1812167075180177408),
  (150, 4, 1435235744798667264), (156, 4, 1591086006097475328), (162, 4, 1823694382321998080),
  (168, 4, 1769813774421872640), (174, 4, 1562198467166305536), (180, 4, 1653870237117683200),
  (186, 4, 1521997328860464128), (192, 4, 1545402396900235776), (198, 4, 1620973595097794560),
  (204, 4, 1389100195972005376), (210, 4, 1120214626073471616), (216, 4, 1511085995968742144),
  (222, 4, 2148467830561458944), (228, 4, 2622290604162974208), (234, 4, 1962494663495664384),
  (240, 4, 2298959927569097472), (246, 4, 3064387597250451456)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `14` in `field14Rows2`, with `96 ≤ a ≤ 246`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field14Rows2_all : field14Rows2.all (evenOpRowCheck 14) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
