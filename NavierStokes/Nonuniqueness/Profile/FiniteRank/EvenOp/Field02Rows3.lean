/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 2, rows 228 to 384

The node tests of the tested `β` rows `228 ≤ a ≤ 384` of the stored even field 2 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 2 with `228 ≤ a ≤ 384`. -/
def field02Rows3 : List (ℕ × ℕ × ℕ) := [
  (228, 6, 3803564196672224256), (234, 6, 4128902215751773184), (240, 2, 4536456670430222848),
  (246, 4, 5046944389246415872), (252, 4, 5934747164514392064), (258, 4, 7095977148767067136),
  (264, 4, 8000737725555449856), (270, 4, 8218926451836179456), (276, 4, 7098789412926500864),
  (282, 4, 5374951968422617088), (288, 2, 5604793610693919744), (294, 6, 4650187576244282368),
  (300, 6, 2311147720056842752), (306, 6, 1230540336094449920), (312, 6, 721041764187053696),
  (318, 6, 437618661494906240), (324, 6, 275692100060864160), (330, 6, 178964087589342784),
  (336, 6, 119214318432210752), (342, 6, 81139507297556800), (348, 6, 55612347065798088),
  (354, 6, 38236561520677832), (360, 6, 26324730004835756), (366, 6, 18217352489266772),
  (372, 6, 12851594494479426), (378, 6, 9264030722263202), (384, 6, 6778876302619048)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `2` in `field02Rows3`, with `228 ≤ a ≤ 384`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field02Rows3_all : field02Rows3.all (evenOpRowCheck 2) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
