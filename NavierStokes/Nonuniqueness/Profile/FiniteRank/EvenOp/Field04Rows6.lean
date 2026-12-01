/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 4, rows 492 to 603

The node tests of the tested `β` rows `492 ≤ a ≤ 603` of the stored even field 4 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 4 with `492 ≤ a ≤ 603`. -/
def field04Rows6 : List (ℕ × ℕ × ℕ) := [
  (492, 6, 29030745217768), (496, 6, 22589520394831), (500, 6, 17409449322663),
  (504, 6, 13113688457425), (508, 6, 9890816718117), (512, 6, 7383304937951),
  (516, 6, 5332364153941), (520, 6, 3792447857349), (524, 6, 2708768858260),
  (528, 6, 1891701198471), (532, 6, 1289459238267), (536, 6, 895351618727), (540, 6, 639095693807),
  (544, 6, 455594982193), (548, 6, 331483287549), (552, 6, 247441895314), (556, 6, 192429873317),
  (560, 6, 156668368550), (564, 6, 133247815404), (568, 6, 121739348137), (572, 6, 116048223861),
  (576, 6, 108728003465), (580, 6, 107565404892), (584, 6, 104965084559), (588, 6, 104337434201),
  (592, 6, 102426700373), (596, 6, 101063853234), (600, 6, 100541762929), (603, 6, 100092833096)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `4` in `field04Rows6`, with `492 ≤ a ≤ 603`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field04Rows6_all : field04Rows6.all (evenOpRowCheck 4) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
