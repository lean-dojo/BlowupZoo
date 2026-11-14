/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P9G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P9G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P9G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P9G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P9G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P9G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P9G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P9G3

/-!
# The odd table kernel on panel `9`

The flags of the `32` nodes of panel `9` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `9`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP9 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 9 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP9N0, oddTabFlagP9N1, oddTabFlagP9N2, oddTabFlagP9N3,
    oddTabFlagP9N4, oddTabFlagP9N5, oddTabFlagP9N6, oddTabFlagP9N7,
    oddTabFlagP9N8, oddTabFlagP9N9, oddTabFlagP9N10, oddTabFlagP9N11,
    oddTabFlagP9N12, oddTabFlagP9N13, oddTabFlagP9N14, oddTabFlagP9N15,
    oddTabFlagP9N16, oddTabFlagP9N17, oddTabFlagP9N18, oddTabFlagP9N19,
    oddTabFlagP9N20, oddTabFlagP9N21, oddTabFlagP9N22, oddTabFlagP9N23,
    oddTabFlagP9N24, oddTabFlagP9N25, oddTabFlagP9N26, oddTabFlagP9N27,
    oddTabFlagP9N28, oddTabFlagP9N29, oddTabFlagP9N30, oddTabFlagP9N31]

/-- The pair rows of the `32` nodes of panel `9` with the node weights, plus the bias. -/
def oddTabPanelLitP9 : ℕ := precomputed% 20800 0x6ef4d8a169e366bf
  computed_nat% (Int.toNat (
      (gramNodeWeight 9 0 : ℤ) * pairsWide 650 oddTabLitP9N0 +
      (gramNodeWeight 9 1 : ℤ) * pairsWide 650 oddTabLitP9N1 +
      (gramNodeWeight 9 2 : ℤ) * pairsWide 650 oddTabLitP9N2 +
      (gramNodeWeight 9 3 : ℤ) * pairsWide 650 oddTabLitP9N3 +
      (gramNodeWeight 9 4 : ℤ) * pairsWide 650 oddTabLitP9N4 +
      (gramNodeWeight 9 5 : ℤ) * pairsWide 650 oddTabLitP9N5 +
      (gramNodeWeight 9 6 : ℤ) * pairsWide 650 oddTabLitP9N6 +
      (gramNodeWeight 9 7 : ℤ) * pairsWide 650 oddTabLitP9N7 +
      (gramNodeWeight 9 8 : ℤ) * pairsWide 650 oddTabLitP9N8 +
      (gramNodeWeight 9 9 : ℤ) * pairsWide 650 oddTabLitP9N9 +
      (gramNodeWeight 9 10 : ℤ) * pairsWide 650 oddTabLitP9N10 +
      (gramNodeWeight 9 11 : ℤ) * pairsWide 650 oddTabLitP9N11 +
      (gramNodeWeight 9 12 : ℤ) * pairsWide 650 oddTabLitP9N12 +
      (gramNodeWeight 9 13 : ℤ) * pairsWide 650 oddTabLitP9N13 +
      (gramNodeWeight 9 14 : ℤ) * pairsWide 650 oddTabLitP9N14 +
      (gramNodeWeight 9 15 : ℤ) * pairsWide 650 oddTabLitP9N15 +
      (gramNodeWeight 9 16 : ℤ) * pairsWide 650 oddTabLitP9N16 +
      (gramNodeWeight 9 17 : ℤ) * pairsWide 650 oddTabLitP9N17 +
      (gramNodeWeight 9 18 : ℤ) * pairsWide 650 oddTabLitP9N18 +
      (gramNodeWeight 9 19 : ℤ) * pairsWide 650 oddTabLitP9N19 +
      (gramNodeWeight 9 20 : ℤ) * pairsWide 650 oddTabLitP9N20 +
      (gramNodeWeight 9 21 : ℤ) * pairsWide 650 oddTabLitP9N21 +
      (gramNodeWeight 9 22 : ℤ) * pairsWide 650 oddTabLitP9N22 +
      (gramNodeWeight 9 23 : ℤ) * pairsWide 650 oddTabLitP9N23 +
      (gramNodeWeight 9 24 : ℤ) * pairsWide 650 oddTabLitP9N24 +
      (gramNodeWeight 9 25 : ℤ) * pairsWide 650 oddTabLitP9N25 +
      (gramNodeWeight 9 26 : ℤ) * pairsWide 650 oddTabLitP9N26 +
      (gramNodeWeight 9 27 : ℤ) * pairsWide 650 oddTabLitP9N27 +
      (gramNodeWeight 9 28 : ℤ) * pairsWide 650 oddTabLitP9N28 +
      (gramNodeWeight 9 29 : ℤ) * pairsWide 650 oddTabLitP9N29 +
      (gramNodeWeight 9 30 : ℤ) * pairsWide 650 oddTabLitP9N30 +
      (gramNodeWeight 9 31 : ℤ) * pairsWide 650 oddTabLitP9N31 +
      zBias 256 650))

/-- The panel `9` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP9 : (oddTabPanelLitP9 : ℤ) = oddTabPanelSum 9 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP9N0, oddTabP9N1, oddTabP9N2, oddTabP9N3,
    oddTabP9N4, oddTabP9N5, oddTabP9N6, oddTabP9N7,
    oddTabP9N8, oddTabP9N9, oddTabP9N10, oddTabP9N11,
    oddTabP9N12, oddTabP9N13, oddTabP9N14, oddTabP9N15,
    oddTabP9N16, oddTabP9N17, oddTabP9N18, oddTabP9N19,
    oddTabP9N20, oddTabP9N21, oddTabP9N22, oddTabP9N23,
    oddTabP9N24, oddTabP9N25, oddTabP9N26, oddTabP9N27,
    oddTabP9N28, oddTabP9N29, oddTabP9N30, oddTabP9N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
