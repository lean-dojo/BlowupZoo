/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 3, rows 484 to 596

The node tests of the tested `β` rows `484 ≤ a ≤ 596` of the stored even field 3 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 3 with `484 ≤ a ≤ 596`. -/
def field03Rows6 : List (ℕ × ℕ × ℕ) := [
  (484, 6, 131561786454384), (488, 6, 110177477907214), (492, 6, 91811799759479),
  (496, 6, 76098573320143), (500, 6, 62510657526968), (504, 6, 51137313393470),
  (508, 6, 41444224850045), (512, 6, 33327624761045), (516, 6, 26587451652393),
  (520, 6, 21014222794687), (524, 6, 16430086288006), (528, 6, 12719252184204),
  (532, 6, 9708479786787), (536, 6, 7305660508254), (540, 6, 5430689473727),
  (544, 6, 3991979563075), (548, 6, 2868996785569), (552, 6, 2017052638521),
  (556, 6, 1394285755292), (560, 6, 953237241273), (564, 6, 637254154506), (568, 6, 428521326531),
  (572, 6, 286759339362), (576, 6, 200666897502), (580, 6, 147892228190), (584, 6, 121010145601),
  (588, 6, 108647315938), (592, 6, 104524944690), (596, 6, 101716187349)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `3` in `field03Rows6`, with `484 ≤ a ≤ 596`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field03Rows6_all : field03Rows6.all (evenOpRowCheck 3) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
