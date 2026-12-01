/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 2, rows 0 to 92

The node tests of the tested `β` rows `0 ≤ a ≤ 92` of the stored even field 2 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 2 with `0 ≤ a ≤ 92`. -/
def field02Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 6, 11788537385645340672), (4, 6, 11766485937194692608), (8, 6, 11697591461854173184),
  (12, 6, 11581155822781556736), (16, 6, 11417663320453302272), (20, 6, 11244916251461378048),
  (24, 2, 11272343284563425280), (28, 4, 11464279783025745920), (32, 4, 11758258519675525120),
  (36, 4, 12111177945358684160), (40, 4, 12495811093085757440), (44, 4, 12889186386324527104),
  (48, 1, 13275875883493015552), (52, 3, 13642438644690020352), (56, 3, 13982630533979924480),
  (60, 3, 14285872279295938560), (64, 3, 14546366262111954944), (68, 3, 14759423986077851648),
  (72, 1, 14920899716887764992), (76, 2, 15028041988533731328), (80, 2, 15077222267974088704),
  (84, 2, 15068140280037486592), (88, 2, 15000923468763570176), (92, 2, 14875945092444946432)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `2` in `field02Rows1`, with `0 ≤ a ≤ 92`, satisfies
the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`. -/
theorem field02Rows1_all : field02Rows1.all (evenOpRowCheck 2) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
