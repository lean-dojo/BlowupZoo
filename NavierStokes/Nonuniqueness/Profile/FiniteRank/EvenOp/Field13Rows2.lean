/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 13, rows 174 to 342

The node tests of the tested `β` rows `174 ≤ a ≤ 342` of the stored even field 13 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 13 with `174 ≤ a ≤ 342`. -/
def field13Rows2 : List (ℕ × ℕ × ℕ) := [
  (174, 9, 2542461820772166656), (180, 9, 2582324577253865984), (186, 9, 2605525722553521664),
  (192, 9, 2623665428742390272), (198, 9, 2658489496538262016), (204, 9, 2726510489133851136),
  (210, 9, 2824451709614301696), (216, 9, 2923065248050539520), (222, 9, 2973290076310927872),
  (228, 9, 2932971933674123264), (234, 9, 2807845054183313408), (240, 9, 2595389581190042624),
  (246, 9, 2167779013415549184), (252, 9, 1782339567251853312), (258, 9, 2069313607721532160),
  (264, 3, 2716411333932626432), (270, 6, 3721941587282965504), (276, 6, 4365578868774578176),
  (282, 6, 4522988296543289856), (288, 6, 4030508820512648192), (294, 6, 2694317601256172544),
  (300, 6, 1608704216754571520), (306, 6, 713529581255752576), (312, 3, 263789694559556832),
  (318, 9, 126559907984762704), (324, 9, 72391511509629072), (330, 9, 42822278676667048),
  (336, 9, 25352916540786272), (342, 9, 14936178928633128)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `13` in `field13Rows2`, with `174 ≤ a ≤ 342`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field13Rows2_all : field13Rows2.all (evenOpRowCheck 13) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
