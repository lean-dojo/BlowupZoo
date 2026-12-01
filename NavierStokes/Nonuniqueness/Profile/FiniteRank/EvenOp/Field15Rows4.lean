/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 15, rows 456 to 606

The node tests of the tested `β` rows `456 ≤ a ≤ 606` of the stored even field 15 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 15 with `456 ≤ a ≤ 606`. -/
def field15Rows4 : List (ℕ × ℕ × ℕ) := [
  (456, 9, 97059086853582), (462, 9, 71722422185220), (468, 9, 52978207264402),
  (474, 9, 38971397394008), (480, 9, 28618248605555), (486, 9, 20845973002971),
  (492, 9, 15134955682864), (498, 9, 11023798961907), (504, 9, 8484559302369),
  (510, 9, 6381754206109), (516, 9, 4737015760853), (522, 9, 3419596319538),
  (528, 9, 2443570321246), (534, 9, 1710789195875), (540, 9, 1134438488790),
  (546, 9, 757928547157), (552, 9, 491326319695), (558, 9, 317504135732), (564, 9, 218224599489),
  (570, 9, 155338833256), (576, 9, 123064247345), (582, 9, 107938705022), (588, 9, 103042335050),
  (594, 9, 101696854862), (600, 9, 100303173296), (606, 9, 100000039928)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `15` in `field15Rows4`, with `456 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field15Rows4_all : field15Rows4.all (evenOpRowCheck 15) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
