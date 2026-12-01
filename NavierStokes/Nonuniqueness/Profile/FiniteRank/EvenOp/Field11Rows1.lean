/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 11, rows 0 to 90

The node tests of the tested `β` rows `0 ≤ a ≤ 90` of the stored even field 11 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 11 with `0 ≤ a ≤ 90`. -/
def field11Rows1 : List (ℕ × ℕ × ℕ) := [
  (0, 6, 27977500756298831872), (2, 6, 27839886818851313664), (4, 6, 27428589818647173120),
  (6, 6, 26749813085725595648), (8, 6, 25814881599629117440), (10, 6, 24639162593383512064),
  (12, 6, 23350650170337781760), (14, 6, 22297855341482387456), (16, 6, 21437070426047232000),
  (18, 6, 20691719853956204544), (20, 6, 20005724555527907328), (22, 6, 19351143479522031616),
  (24, 3, 18721303795732916224), (28, 9, 17580550359873622016), (32, 9, 16798504803279282176),
  (36, 9, 16285937208638861312), (40, 9, 15604012569310875648), (44, 9, 14524563008854822912),
  (48, 3, 13053973521898311680), (52, 12, 11288912737020153856), (56, 12, 9376133141202591744),
  (60, 12, 7635867944275247104), (64, 12, 6343711222505120768), (68, 12, 5515904036623475712),
  (72, 4, 6050325788339611648), (78, 4, 5855596782604368896), (84, 4, 5849353665217362944),
  (90, 4, 5502769540714038272)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `11` in `field11Rows1`, with `0 ≤ a ≤ 90`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field11Rows1_all : field11Rows1.all (evenOpRowCheck 11) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
