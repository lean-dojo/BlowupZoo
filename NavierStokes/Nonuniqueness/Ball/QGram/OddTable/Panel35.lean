/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P35G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P35G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P35G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P35G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P35G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P35G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P35G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P35G3

/-!
# The odd table kernel on panel `35`

The flags of the `32` nodes of panel `35` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `35`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP35 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 35 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP35N0, oddTabFlagP35N1, oddTabFlagP35N2, oddTabFlagP35N3,
    oddTabFlagP35N4, oddTabFlagP35N5, oddTabFlagP35N6, oddTabFlagP35N7,
    oddTabFlagP35N8, oddTabFlagP35N9, oddTabFlagP35N10, oddTabFlagP35N11,
    oddTabFlagP35N12, oddTabFlagP35N13, oddTabFlagP35N14, oddTabFlagP35N15,
    oddTabFlagP35N16, oddTabFlagP35N17, oddTabFlagP35N18, oddTabFlagP35N19,
    oddTabFlagP35N20, oddTabFlagP35N21, oddTabFlagP35N22, oddTabFlagP35N23,
    oddTabFlagP35N24, oddTabFlagP35N25, oddTabFlagP35N26, oddTabFlagP35N27,
    oddTabFlagP35N28, oddTabFlagP35N29, oddTabFlagP35N30, oddTabFlagP35N31]

/-- The pair rows of the `32` nodes of panel `35` with the node weights, plus the bias. -/
def oddTabPanelLitP35 : ℕ := precomputed% 20800 0x5f507fb5cf428b20
  computed_nat% (Int.toNat (
      (gramNodeWeight 35 0 : ℤ) * pairsWide 650 oddTabLitP35N0 +
      (gramNodeWeight 35 1 : ℤ) * pairsWide 650 oddTabLitP35N1 +
      (gramNodeWeight 35 2 : ℤ) * pairsWide 650 oddTabLitP35N2 +
      (gramNodeWeight 35 3 : ℤ) * pairsWide 650 oddTabLitP35N3 +
      (gramNodeWeight 35 4 : ℤ) * pairsWide 650 oddTabLitP35N4 +
      (gramNodeWeight 35 5 : ℤ) * pairsWide 650 oddTabLitP35N5 +
      (gramNodeWeight 35 6 : ℤ) * pairsWide 650 oddTabLitP35N6 +
      (gramNodeWeight 35 7 : ℤ) * pairsWide 650 oddTabLitP35N7 +
      (gramNodeWeight 35 8 : ℤ) * pairsWide 650 oddTabLitP35N8 +
      (gramNodeWeight 35 9 : ℤ) * pairsWide 650 oddTabLitP35N9 +
      (gramNodeWeight 35 10 : ℤ) * pairsWide 650 oddTabLitP35N10 +
      (gramNodeWeight 35 11 : ℤ) * pairsWide 650 oddTabLitP35N11 +
      (gramNodeWeight 35 12 : ℤ) * pairsWide 650 oddTabLitP35N12 +
      (gramNodeWeight 35 13 : ℤ) * pairsWide 650 oddTabLitP35N13 +
      (gramNodeWeight 35 14 : ℤ) * pairsWide 650 oddTabLitP35N14 +
      (gramNodeWeight 35 15 : ℤ) * pairsWide 650 oddTabLitP35N15 +
      (gramNodeWeight 35 16 : ℤ) * pairsWide 650 oddTabLitP35N16 +
      (gramNodeWeight 35 17 : ℤ) * pairsWide 650 oddTabLitP35N17 +
      (gramNodeWeight 35 18 : ℤ) * pairsWide 650 oddTabLitP35N18 +
      (gramNodeWeight 35 19 : ℤ) * pairsWide 650 oddTabLitP35N19 +
      (gramNodeWeight 35 20 : ℤ) * pairsWide 650 oddTabLitP35N20 +
      (gramNodeWeight 35 21 : ℤ) * pairsWide 650 oddTabLitP35N21 +
      (gramNodeWeight 35 22 : ℤ) * pairsWide 650 oddTabLitP35N22 +
      (gramNodeWeight 35 23 : ℤ) * pairsWide 650 oddTabLitP35N23 +
      (gramNodeWeight 35 24 : ℤ) * pairsWide 650 oddTabLitP35N24 +
      (gramNodeWeight 35 25 : ℤ) * pairsWide 650 oddTabLitP35N25 +
      (gramNodeWeight 35 26 : ℤ) * pairsWide 650 oddTabLitP35N26 +
      (gramNodeWeight 35 27 : ℤ) * pairsWide 650 oddTabLitP35N27 +
      (gramNodeWeight 35 28 : ℤ) * pairsWide 650 oddTabLitP35N28 +
      (gramNodeWeight 35 29 : ℤ) * pairsWide 650 oddTabLitP35N29 +
      (gramNodeWeight 35 30 : ℤ) * pairsWide 650 oddTabLitP35N30 +
      (gramNodeWeight 35 31 : ℤ) * pairsWide 650 oddTabLitP35N31 +
      zBias 256 650))

/-- The panel `35` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP35 : (oddTabPanelLitP35 : ℤ) = oddTabPanelSum 35 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP35N0, oddTabP35N1, oddTabP35N2, oddTabP35N3,
    oddTabP35N4, oddTabP35N5, oddTabP35N6, oddTabP35N7,
    oddTabP35N8, oddTabP35N9, oddTabP35N10, oddTabP35N11,
    oddTabP35N12, oddTabP35N13, oddTabP35N14, oddTabP35N15,
    oddTabP35N16, oddTabP35N17, oddTabP35N18, oddTabP35N19,
    oddTabP35N20, oddTabP35N21, oddTabP35N22, oddTabP35N23,
    oddTabP35N24, oddTabP35N25, oddTabP35N26, oddTabP35N27,
    oddTabP35N28, oddTabP35N29, oddTabP35N30, oddTabP35N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
