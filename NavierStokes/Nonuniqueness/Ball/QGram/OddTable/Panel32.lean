/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P32G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P32G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P32G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P32G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P32G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P32G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P32G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P32G3

/-!
# The odd table kernel on panel `32`

The flags of the `32` nodes of panel `32` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `32`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP32 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 32 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP32N0, oddTabFlagP32N1, oddTabFlagP32N2, oddTabFlagP32N3,
    oddTabFlagP32N4, oddTabFlagP32N5, oddTabFlagP32N6, oddTabFlagP32N7,
    oddTabFlagP32N8, oddTabFlagP32N9, oddTabFlagP32N10, oddTabFlagP32N11,
    oddTabFlagP32N12, oddTabFlagP32N13, oddTabFlagP32N14, oddTabFlagP32N15,
    oddTabFlagP32N16, oddTabFlagP32N17, oddTabFlagP32N18, oddTabFlagP32N19,
    oddTabFlagP32N20, oddTabFlagP32N21, oddTabFlagP32N22, oddTabFlagP32N23,
    oddTabFlagP32N24, oddTabFlagP32N25, oddTabFlagP32N26, oddTabFlagP32N27,
    oddTabFlagP32N28, oddTabFlagP32N29, oddTabFlagP32N30, oddTabFlagP32N31]

/-- The pair rows of the `32` nodes of panel `32` with the node weights, plus the bias. -/
def oddTabPanelLitP32 : ℕ := precomputed% 20800 0x6bc54fa7f0df4fb9
  computed_nat% (Int.toNat (
      (gramNodeWeight 32 0 : ℤ) * pairsWide 650 oddTabLitP32N0 +
      (gramNodeWeight 32 1 : ℤ) * pairsWide 650 oddTabLitP32N1 +
      (gramNodeWeight 32 2 : ℤ) * pairsWide 650 oddTabLitP32N2 +
      (gramNodeWeight 32 3 : ℤ) * pairsWide 650 oddTabLitP32N3 +
      (gramNodeWeight 32 4 : ℤ) * pairsWide 650 oddTabLitP32N4 +
      (gramNodeWeight 32 5 : ℤ) * pairsWide 650 oddTabLitP32N5 +
      (gramNodeWeight 32 6 : ℤ) * pairsWide 650 oddTabLitP32N6 +
      (gramNodeWeight 32 7 : ℤ) * pairsWide 650 oddTabLitP32N7 +
      (gramNodeWeight 32 8 : ℤ) * pairsWide 650 oddTabLitP32N8 +
      (gramNodeWeight 32 9 : ℤ) * pairsWide 650 oddTabLitP32N9 +
      (gramNodeWeight 32 10 : ℤ) * pairsWide 650 oddTabLitP32N10 +
      (gramNodeWeight 32 11 : ℤ) * pairsWide 650 oddTabLitP32N11 +
      (gramNodeWeight 32 12 : ℤ) * pairsWide 650 oddTabLitP32N12 +
      (gramNodeWeight 32 13 : ℤ) * pairsWide 650 oddTabLitP32N13 +
      (gramNodeWeight 32 14 : ℤ) * pairsWide 650 oddTabLitP32N14 +
      (gramNodeWeight 32 15 : ℤ) * pairsWide 650 oddTabLitP32N15 +
      (gramNodeWeight 32 16 : ℤ) * pairsWide 650 oddTabLitP32N16 +
      (gramNodeWeight 32 17 : ℤ) * pairsWide 650 oddTabLitP32N17 +
      (gramNodeWeight 32 18 : ℤ) * pairsWide 650 oddTabLitP32N18 +
      (gramNodeWeight 32 19 : ℤ) * pairsWide 650 oddTabLitP32N19 +
      (gramNodeWeight 32 20 : ℤ) * pairsWide 650 oddTabLitP32N20 +
      (gramNodeWeight 32 21 : ℤ) * pairsWide 650 oddTabLitP32N21 +
      (gramNodeWeight 32 22 : ℤ) * pairsWide 650 oddTabLitP32N22 +
      (gramNodeWeight 32 23 : ℤ) * pairsWide 650 oddTabLitP32N23 +
      (gramNodeWeight 32 24 : ℤ) * pairsWide 650 oddTabLitP32N24 +
      (gramNodeWeight 32 25 : ℤ) * pairsWide 650 oddTabLitP32N25 +
      (gramNodeWeight 32 26 : ℤ) * pairsWide 650 oddTabLitP32N26 +
      (gramNodeWeight 32 27 : ℤ) * pairsWide 650 oddTabLitP32N27 +
      (gramNodeWeight 32 28 : ℤ) * pairsWide 650 oddTabLitP32N28 +
      (gramNodeWeight 32 29 : ℤ) * pairsWide 650 oddTabLitP32N29 +
      (gramNodeWeight 32 30 : ℤ) * pairsWide 650 oddTabLitP32N30 +
      (gramNodeWeight 32 31 : ℤ) * pairsWide 650 oddTabLitP32N31 +
      zBias 256 650))

/-- The panel `32` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP32 : (oddTabPanelLitP32 : ℤ) = oddTabPanelSum 32 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP32N0, oddTabP32N1, oddTabP32N2, oddTabP32N3,
    oddTabP32N4, oddTabP32N5, oddTabP32N6, oddTabP32N7,
    oddTabP32N8, oddTabP32N9, oddTabP32N10, oddTabP32N11,
    oddTabP32N12, oddTabP32N13, oddTabP32N14, oddTabP32N15,
    oddTabP32N16, oddTabP32N17, oddTabP32N18, oddTabP32N19,
    oddTabP32N20, oddTabP32N21, oddTabP32N22, oddTabP32N23,
    oddTabP32N24, oddTabP32N25, oddTabP32N26, oddTabP32N27,
    oddTabP32N28, oddTabP32N29, oddTabP32N30, oddTabP32N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
