/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 3, rows 0 to 78

The node tests of the tested `β` rows `0 ≤ a ≤ 78` of the stored even field 3 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 3 with `0 ≤ a ≤ 78`. -/
def field03Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 4, 12436508816849340416), (3, 4, 12414095540509700096), (6, 4, 12345760545077772288),
  (9, 4, 12231454456905052160), (12, 4, 12071734483354783744), (15, 4, 11867661856647057408),
  (18, 4, 11630982762776539136), (21, 4, 11513871472140740608), (24, 4, 11528687340425109504),
  (27, 4, 11633626233753067520), (30, 4, 11797404770125660160), (33, 4, 11996206186415173632),
  (36, 4, 12215436387340232704), (39, 4, 12438396508207843328), (42, 4, 12656647759811485696),
  (45, 4, 12865023411331237888), (48, 4, 13053161253504563200), (51, 4, 13214897077286084608),
  (54, 4, 13344328419588986880), (57, 4, 13445200928366467072), (60, 4, 13512223894650763264),
  (63, 4, 13535397988312072192), (66, 4, 13519453800843104256), (69, 4, 13470217758136698880),
  (72, 4, 13366104565924993024), (75, 4, 13236919469659418624), (78, 4, 13054587463383793664)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `3` in `field03Rows1`, with `0 ≤ a ≤ 78`, satisfies
the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`. -/
theorem field03Rows1_all : field03Rows1.all (evenOpRowCheck 3) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
