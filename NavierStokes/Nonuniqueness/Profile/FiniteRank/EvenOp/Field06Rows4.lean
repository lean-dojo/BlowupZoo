/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 6, rows 366 to 522

The node tests of the tested `β` rows `366 ≤ a ≤ 522` of the stored even field 6 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 6 with `366 ≤ a ≤ 522`. -/
def field06Rows4 : List (ℕ × ℕ × ℕ) := [
  (366, 4, 14861040022748886), (372, 4, 10549658888847122), (378, 4, 7683108927128817),
  (384, 4, 5666481366227043), (390, 4, 4222397708865746), (396, 4, 3172346719958003),
  (402, 4, 2399643358670624), (408, 4, 1823805099251928), (414, 4, 1391986064315046),
  (420, 4, 1064845310081630), (426, 4, 816364956810817), (432, 4, 625977376147222),
  (438, 4, 480212971302941), (444, 4, 367681951641494), (450, 4, 281267363595773),
  (456, 4, 214332212074851), (462, 4, 162967156796774), (468, 4, 123183239273211),
  (474, 4, 92731595013214), (480, 4, 69278590734674), (486, 4, 51394671811542),
  (492, 4, 37963916470495), (498, 4, 29669804421780), (504, 4, 22833271918922),
  (510, 4, 17231555636181), (516, 4, 12777669281178), (522, 4, 9261044471747)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `6` in `field06Rows4`, with `366 ≤ a ≤ 522`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field06Rows4_all : field06Rows4.all (evenOpRowCheck 6) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
