/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P5G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P5G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P5G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P5G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P5G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P5G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P5G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P5G3

/-!
# The odd table kernel on panel `5`

The flags of the `32` nodes of panel `5` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `5`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP5 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 5 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP5N0, oddTabFlagP5N1, oddTabFlagP5N2, oddTabFlagP5N3,
    oddTabFlagP5N4, oddTabFlagP5N5, oddTabFlagP5N6, oddTabFlagP5N7,
    oddTabFlagP5N8, oddTabFlagP5N9, oddTabFlagP5N10, oddTabFlagP5N11,
    oddTabFlagP5N12, oddTabFlagP5N13, oddTabFlagP5N14, oddTabFlagP5N15,
    oddTabFlagP5N16, oddTabFlagP5N17, oddTabFlagP5N18, oddTabFlagP5N19,
    oddTabFlagP5N20, oddTabFlagP5N21, oddTabFlagP5N22, oddTabFlagP5N23,
    oddTabFlagP5N24, oddTabFlagP5N25, oddTabFlagP5N26, oddTabFlagP5N27,
    oddTabFlagP5N28, oddTabFlagP5N29, oddTabFlagP5N30, oddTabFlagP5N31]

/-- The pair rows of the `32` nodes of panel `5` with the node weights, plus the bias. -/
def oddTabPanelLitP5 : ℕ := precomputed% 20800 0x8362d277d0b908c5
  computed_nat% (Int.toNat (
      (gramNodeWeight 5 0 : ℤ) * pairsWide 650 oddTabLitP5N0 +
      (gramNodeWeight 5 1 : ℤ) * pairsWide 650 oddTabLitP5N1 +
      (gramNodeWeight 5 2 : ℤ) * pairsWide 650 oddTabLitP5N2 +
      (gramNodeWeight 5 3 : ℤ) * pairsWide 650 oddTabLitP5N3 +
      (gramNodeWeight 5 4 : ℤ) * pairsWide 650 oddTabLitP5N4 +
      (gramNodeWeight 5 5 : ℤ) * pairsWide 650 oddTabLitP5N5 +
      (gramNodeWeight 5 6 : ℤ) * pairsWide 650 oddTabLitP5N6 +
      (gramNodeWeight 5 7 : ℤ) * pairsWide 650 oddTabLitP5N7 +
      (gramNodeWeight 5 8 : ℤ) * pairsWide 650 oddTabLitP5N8 +
      (gramNodeWeight 5 9 : ℤ) * pairsWide 650 oddTabLitP5N9 +
      (gramNodeWeight 5 10 : ℤ) * pairsWide 650 oddTabLitP5N10 +
      (gramNodeWeight 5 11 : ℤ) * pairsWide 650 oddTabLitP5N11 +
      (gramNodeWeight 5 12 : ℤ) * pairsWide 650 oddTabLitP5N12 +
      (gramNodeWeight 5 13 : ℤ) * pairsWide 650 oddTabLitP5N13 +
      (gramNodeWeight 5 14 : ℤ) * pairsWide 650 oddTabLitP5N14 +
      (gramNodeWeight 5 15 : ℤ) * pairsWide 650 oddTabLitP5N15 +
      (gramNodeWeight 5 16 : ℤ) * pairsWide 650 oddTabLitP5N16 +
      (gramNodeWeight 5 17 : ℤ) * pairsWide 650 oddTabLitP5N17 +
      (gramNodeWeight 5 18 : ℤ) * pairsWide 650 oddTabLitP5N18 +
      (gramNodeWeight 5 19 : ℤ) * pairsWide 650 oddTabLitP5N19 +
      (gramNodeWeight 5 20 : ℤ) * pairsWide 650 oddTabLitP5N20 +
      (gramNodeWeight 5 21 : ℤ) * pairsWide 650 oddTabLitP5N21 +
      (gramNodeWeight 5 22 : ℤ) * pairsWide 650 oddTabLitP5N22 +
      (gramNodeWeight 5 23 : ℤ) * pairsWide 650 oddTabLitP5N23 +
      (gramNodeWeight 5 24 : ℤ) * pairsWide 650 oddTabLitP5N24 +
      (gramNodeWeight 5 25 : ℤ) * pairsWide 650 oddTabLitP5N25 +
      (gramNodeWeight 5 26 : ℤ) * pairsWide 650 oddTabLitP5N26 +
      (gramNodeWeight 5 27 : ℤ) * pairsWide 650 oddTabLitP5N27 +
      (gramNodeWeight 5 28 : ℤ) * pairsWide 650 oddTabLitP5N28 +
      (gramNodeWeight 5 29 : ℤ) * pairsWide 650 oddTabLitP5N29 +
      (gramNodeWeight 5 30 : ℤ) * pairsWide 650 oddTabLitP5N30 +
      (gramNodeWeight 5 31 : ℤ) * pairsWide 650 oddTabLitP5N31 +
      zBias 256 650))

/-- The panel `5` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP5 : (oddTabPanelLitP5 : ℤ) = oddTabPanelSum 5 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP5N0, oddTabP5N1, oddTabP5N2, oddTabP5N3,
    oddTabP5N4, oddTabP5N5, oddTabP5N6, oddTabP5N7,
    oddTabP5N8, oddTabP5N9, oddTabP5N10, oddTabP5N11,
    oddTabP5N12, oddTabP5N13, oddTabP5N14, oddTabP5N15,
    oddTabP5N16, oddTabP5N17, oddTabP5N18, oddTabP5N19,
    oddTabP5N20, oddTabP5N21, oddTabP5N22, oddTabP5N23,
    oddTabP5N24, oddTabP5N25, oddTabP5N26, oddTabP5N27,
    oddTabP5N28, oddTabP5N29, oddTabP5N30, oddTabP5N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
