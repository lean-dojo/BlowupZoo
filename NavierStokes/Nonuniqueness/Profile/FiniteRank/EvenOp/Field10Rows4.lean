/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 10, rows 450 to 606

The node tests of the tested `β` rows `450 ≤ a ≤ 606` of the stored even field 10 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 10 with `450 ≤ a ≤ 606`. -/
def field10Rows4 : List (ℕ × ℕ × ℕ) := [
  (450, 9, 175253716034284), (456, 9, 126875501337658), (462, 9, 91742239125143),
  (468, 9, 66006140563119), (474, 9, 47364374447028), (480, 9, 33754131935714),
  (486, 9, 23950838677314), (492, 9, 16828179054809), (498, 9, 11778533817616),
  (504, 9, 8132367981059), (510, 9, 5550493571230), (516, 9, 3753800397744),
  (522, 9, 2502827987816), (528, 9, 1651522195931), (534, 9, 1071817013088),
  (540, 9, 721452090062), (546, 9, 502147867804), (552, 9, 351450006474), (558, 9, 246475150621),
  (564, 9, 183180503729), (570, 9, 138544610663), (576, 9, 116108244849), (582, 9, 106707590903),
  (588, 9, 103105942853), (594, 9, 100859089007), (600, 9, 100377837968), (606, 9, 100000042712)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `10` in `field10Rows4`, with `450 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field10Rows4_all : field10Rows4.all (evenOpRowCheck 10) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
