/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 7, rows 288 to 400

The node tests of the tested `β` rows `288 ≤ a ≤ 400` of the stored even field 7 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 7 with `288 ≤ a ≤ 400`. -/
def field07Rows4 : List (ℕ × ℕ × ℕ) := [
  (288, 6, 11839819172573624320), (292, 6, 11524450177486614528), (296, 6, 9327733399834378240),
  (300, 6, 6265414102047902720), (304, 6, 3896832416695845888), (308, 6, 2330524949570428928),
  (312, 6, 1365031218270428672), (316, 6, 819948802969481088), (320, 6, 503240614763294016),
  (324, 6, 314868933261305664), (328, 6, 200294364447158688), (332, 6, 129191693987475648),
  (336, 6, 83788351024187888), (340, 6, 54674393121450976), (344, 6, 35577693419060992),
  (348, 6, 23028397794969444), (352, 6, 14737950368953964), (356, 6, 9258439165230542),
  (360, 6, 5583472918720117), (364, 6, 4037870163111040), (368, 6, 3215378179582806),
  (372, 6, 2593037842472518), (376, 6, 2111371733555575), (380, 6, 1734725441464748),
  (384, 6, 1436661768148642), (388, 6, 1196332580079629), (392, 6, 1001310152880486),
  (396, 6, 842849203973445), (400, 6, 719041694769666)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `7` in `field07Rows4`, with `288 ≤ a ≤ 400`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field07Rows4_all : field07Rows4.all (evenOpRowCheck 7) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
