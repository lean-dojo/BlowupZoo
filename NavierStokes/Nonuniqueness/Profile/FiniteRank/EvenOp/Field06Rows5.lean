/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 6, rows 528 to 606

The node tests of the tested `β` rows `528 ≤ a ≤ 606` of the stored even field 6 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 6 with `528 ≤ a ≤ 606`. -/
def field06Rows5 : List (ℕ × ℕ × ℕ) := [
  (528, 4, 6549272221705), (534, 4, 4483446440557), (540, 4, 2967399974671),
  (546, 4, 1903137401868), (552, 4, 1189585972959), (558, 4, 716666052758), (564, 4, 417415774962),
  (570, 4, 250341644102), (576, 4, 159556816783), (582, 4, 119650101600), (588, 4, 108440556925),
  (594, 4, 102746932789), (600, 4, 100615304219), (606, 4, 100000032446)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `6` in `field06Rows5`, with `528 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field06Rows5_all : field06Rows5.all (evenOpRowCheck 6) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
