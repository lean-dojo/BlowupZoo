/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 13, rows 528 to 606

The node tests of the tested `β` rows `528 ≤ a ≤ 606` of the stored even field 13 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 13 with `528 ≤ a ≤ 606`. -/
def field13Rows4 : List (ℕ × ℕ × ℕ) := [
  (528, 9, 4855162229847), (534, 9, 3254987848972), (540, 9, 2128558148352),
  (546, 9, 1355190587668), (552, 9, 842379465243), (558, 9, 516552609827), (564, 9, 308902496143),
  (570, 9, 196940645618), (576, 9, 139724760949), (582, 9, 112735939572), (588, 9, 103980727386),
  (594, 9, 101867638171), (600, 9, 100379886430), (606, 9, 100000014650)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `13` in `field13Rows4`, with `528 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field13Rows4_all : field13Rows4.all (evenOpRowCheck 13) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
