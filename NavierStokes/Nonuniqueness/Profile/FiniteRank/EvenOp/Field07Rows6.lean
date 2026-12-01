/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Assembly

/-!
# Node tests of the stored even field 7, rows 520 to 606

The node tests of the tested `β` rows `520 ≤ a ≤ 606` of the stored even field 7 pass.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

/-- The tested `β` rows `(a, s, σ)` of the stored even field 7 with `520 ≤ a ≤ 606`. -/
def field07Rows6 : List (ℕ × ℕ × ℕ) := [
  (520, 6, 6927528288189), (524, 6, 5427423101843), (528, 6, 4282867957395),
  (532, 6, 3307245288146), (536, 6, 2549545575082), (540, 6, 1925925499298),
  (544, 6, 1421414479839), (548, 6, 1048317740110), (552, 6, 769397885548), (556, 6, 554217506083),
  (560, 6, 402628539768), (564, 6, 290147481537), (568, 6, 215163201610), (572, 6, 165536990471),
  (576, 6, 137992639059), (580, 6, 118004826880), (584, 6, 110435255805), (588, 6, 106067036090),
  (592, 6, 104898742857), (596, 6, 101891613824), (600, 3, 100742425706), (603, 9, 100136007529),
  (606, 9, 100000048947)]

set_option maxRecDepth 100000 in
/-- Every tested row `(a, s, σ)` of stored field `7` in `field07Rows6`, with `520 ≤ a ≤ 606`,
satisfies the β-index guard and the spectral node tests at θ stride `s` with squared target `σ^2`.
-/
theorem field07Rows6_all : field07Rows6.all (evenOpRowCheck 7) = true := by decide +kernel

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
