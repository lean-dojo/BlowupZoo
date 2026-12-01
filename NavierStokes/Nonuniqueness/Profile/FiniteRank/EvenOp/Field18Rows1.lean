/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 18, rows 0 to 114

The node tests of the tested `β` rows `0 ≤ a ≤ 114` of the stored even field 18 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 18 with `0 ≤ a ≤ 114`. -/
def field18Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 4, 25294577927344617472), (3, 4, 24758524223669016576), (6, 4, 23185376446491822080),
  (9, 4, 20834714639032506368), (12, 4, 18870150250693498880), (15, 4, 17256059556670986240),
  (18, 4, 15683506889122637824), (21, 4, 14035835052447612928), (24, 4, 14510696199505078272),
  (28, 12, 14490730853905803264), (32, 12, 13027954342469871616), (36, 12, 11243202078663387136),
  (40, 12, 9031942518163909632), (44, 12, 6865318597918985216), (48, 6, 5347366597889738752),
  (52, 18, 6872525527282506752), (56, 18, 7106522459791312896), (60, 18, 6106095236669857792),
  (64, 18, 4714162787971042304), (68, 18, 3727061076749752320), (72, 3, 2865985037402921984),
  (78, 3, 3399245406272811008), (84, 3, 3699956682490609664), (90, 3, 2672579311760512000),
  (96, 3, 2277727891223120640), (102, 3, 2377434972505823744), (108, 3, 2934376393249167360),
  (114, 3, 2760292634316363776)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `18` in `field18Rows1`, with `0 ≤ a ≤ 114`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field18Rows1_all : field18Rows1.all (evenOpRowCheck 18) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
