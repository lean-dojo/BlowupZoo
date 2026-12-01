/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 16, rows 102 to 258

The node tests of the tested `β` rows `102 ≤ a ≤ 258` of the stored even field 16 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 16 with `102 ≤ a ≤ 258`. -/
def field16Rows2 : List (ℕ × ℕ × ℕ) := [
  (102, 4, 2542924157879818752), (108, 4, 1931212809230780672), (114, 4, 2958466250019082240),
  (120, 2, 2741863462496761344), (126, 6, 1911924444493511936), (132, 6, 1331287497438547200),
  (138, 6, 1794302822210995200), (144, 6, 2111352366484797184), (150, 6, 1713447383158499840),
  (156, 6, 1445376394759193856), (162, 6, 1485361713477096960), (168, 6, 1663358477266020608),
  (174, 6, 1672510086435629568), (180, 6, 1189506808100019968), (186, 6, 1105004280697960320),
  (192, 6, 1456637043962451456), (198, 6, 1765952347908032768), (204, 6, 1681512834698643712),
  (210, 6, 1342930965701042432), (216, 6, 1667685485355243008), (222, 6, 2108908394684451328),
  (228, 6, 2040115736307559424), (234, 6, 1456022730416505856), (240, 2, 2106126340803491840),
  (246, 4, 2313497184601872896), (252, 4, 1556380410837111808), (258, 4, 2830238012507698688)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `16` in `field16Rows2`, with `102 ≤ a ≤ 258`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field16Rows2_all : field16Rows2.all (evenOpRowCheck 16) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
