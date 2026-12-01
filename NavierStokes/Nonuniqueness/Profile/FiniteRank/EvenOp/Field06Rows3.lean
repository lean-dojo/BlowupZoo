/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 6, rows 228 to 360

The node tests of the tested `β` rows `228 ≤ a ≤ 360` of the stored even field 6 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 6 with `228 ≤ a ≤ 360`. -/
def field06Rows3 : List (ℕ × ℕ × ℕ) := [
  (228, 3, 2951027428126122496), (234, 3, 3501634650920432128), (240, 3, 4141575592004270592),
  (246, 3, 4607656958911181312), (252, 3, 4610514069625901568), (258, 3, 4549817223376282624),
  (264, 3, 5116964776975803392), (268, 9, 5851938128518414336), (272, 9, 6579529269022344192),
  (276, 9, 7121515101992486912), (280, 9, 7349592580765187072), (284, 9, 8107319371044697088),
  (288, 9, 8143140539784830976), (292, 9, 6741977634401545216), (296, 9, 4905783014120521728),
  (300, 9, 3185513268272980992), (304, 9, 2145307414749328640), (308, 9, 1229513357927178240),
  (312, 1, 651921350467380224), (318, 4, 251033192331096928), (324, 4, 126576569484451584),
  (330, 4, 100854380864673056), (336, 4, 77235067645332368), (342, 4, 57480131472417752),
  (348, 4, 42440175616133224), (354, 4, 30596678404634880), (360, 4, 21454844726732796)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `6` in `field06Rows3`, with `228 ≤ a ≤ 360`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field06Rows3_all : field06Rows3.all (evenOpRowCheck 6) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
