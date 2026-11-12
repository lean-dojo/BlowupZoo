/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P2G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P2G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P2G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P2G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P2G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P2G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P2G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P2G3

/-!
# The odd table kernel on panel `2`

The flags of the `32` nodes of panel `2` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `2`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP2 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 2 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP2N0, oddTabFlagP2N1, oddTabFlagP2N2, oddTabFlagP2N3,
    oddTabFlagP2N4, oddTabFlagP2N5, oddTabFlagP2N6, oddTabFlagP2N7,
    oddTabFlagP2N8, oddTabFlagP2N9, oddTabFlagP2N10, oddTabFlagP2N11,
    oddTabFlagP2N12, oddTabFlagP2N13, oddTabFlagP2N14, oddTabFlagP2N15,
    oddTabFlagP2N16, oddTabFlagP2N17, oddTabFlagP2N18, oddTabFlagP2N19,
    oddTabFlagP2N20, oddTabFlagP2N21, oddTabFlagP2N22, oddTabFlagP2N23,
    oddTabFlagP2N24, oddTabFlagP2N25, oddTabFlagP2N26, oddTabFlagP2N27,
    oddTabFlagP2N28, oddTabFlagP2N29, oddTabFlagP2N30, oddTabFlagP2N31]

/-- The pair rows of the `32` nodes of panel `2` with the node weights, plus the bias. -/
def oddTabPanelLitP2 : ℕ := precomputed% 20800 0x1cfc25aefce99c2c
  computed_nat% (Int.toNat (
      (gramNodeWeight 2 0 : ℤ) * pairsWide 650 oddTabLitP2N0 +
      (gramNodeWeight 2 1 : ℤ) * pairsWide 650 oddTabLitP2N1 +
      (gramNodeWeight 2 2 : ℤ) * pairsWide 650 oddTabLitP2N2 +
      (gramNodeWeight 2 3 : ℤ) * pairsWide 650 oddTabLitP2N3 +
      (gramNodeWeight 2 4 : ℤ) * pairsWide 650 oddTabLitP2N4 +
      (gramNodeWeight 2 5 : ℤ) * pairsWide 650 oddTabLitP2N5 +
      (gramNodeWeight 2 6 : ℤ) * pairsWide 650 oddTabLitP2N6 +
      (gramNodeWeight 2 7 : ℤ) * pairsWide 650 oddTabLitP2N7 +
      (gramNodeWeight 2 8 : ℤ) * pairsWide 650 oddTabLitP2N8 +
      (gramNodeWeight 2 9 : ℤ) * pairsWide 650 oddTabLitP2N9 +
      (gramNodeWeight 2 10 : ℤ) * pairsWide 650 oddTabLitP2N10 +
      (gramNodeWeight 2 11 : ℤ) * pairsWide 650 oddTabLitP2N11 +
      (gramNodeWeight 2 12 : ℤ) * pairsWide 650 oddTabLitP2N12 +
      (gramNodeWeight 2 13 : ℤ) * pairsWide 650 oddTabLitP2N13 +
      (gramNodeWeight 2 14 : ℤ) * pairsWide 650 oddTabLitP2N14 +
      (gramNodeWeight 2 15 : ℤ) * pairsWide 650 oddTabLitP2N15 +
      (gramNodeWeight 2 16 : ℤ) * pairsWide 650 oddTabLitP2N16 +
      (gramNodeWeight 2 17 : ℤ) * pairsWide 650 oddTabLitP2N17 +
      (gramNodeWeight 2 18 : ℤ) * pairsWide 650 oddTabLitP2N18 +
      (gramNodeWeight 2 19 : ℤ) * pairsWide 650 oddTabLitP2N19 +
      (gramNodeWeight 2 20 : ℤ) * pairsWide 650 oddTabLitP2N20 +
      (gramNodeWeight 2 21 : ℤ) * pairsWide 650 oddTabLitP2N21 +
      (gramNodeWeight 2 22 : ℤ) * pairsWide 650 oddTabLitP2N22 +
      (gramNodeWeight 2 23 : ℤ) * pairsWide 650 oddTabLitP2N23 +
      (gramNodeWeight 2 24 : ℤ) * pairsWide 650 oddTabLitP2N24 +
      (gramNodeWeight 2 25 : ℤ) * pairsWide 650 oddTabLitP2N25 +
      (gramNodeWeight 2 26 : ℤ) * pairsWide 650 oddTabLitP2N26 +
      (gramNodeWeight 2 27 : ℤ) * pairsWide 650 oddTabLitP2N27 +
      (gramNodeWeight 2 28 : ℤ) * pairsWide 650 oddTabLitP2N28 +
      (gramNodeWeight 2 29 : ℤ) * pairsWide 650 oddTabLitP2N29 +
      (gramNodeWeight 2 30 : ℤ) * pairsWide 650 oddTabLitP2N30 +
      (gramNodeWeight 2 31 : ℤ) * pairsWide 650 oddTabLitP2N31 +
      zBias 256 650))

/-- The panel `2` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP2 : (oddTabPanelLitP2 : ℤ) = oddTabPanelSum 2 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP2N0, oddTabP2N1, oddTabP2N2, oddTabP2N3,
    oddTabP2N4, oddTabP2N5, oddTabP2N6, oddTabP2N7,
    oddTabP2N8, oddTabP2N9, oddTabP2N10, oddTabP2N11,
    oddTabP2N12, oddTabP2N13, oddTabP2N14, oddTabP2N15,
    oddTabP2N16, oddTabP2N17, oddTabP2N18, oddTabP2N19,
    oddTabP2N20, oddTabP2N21, oddTabP2N22, oddTabP2N23,
    oddTabP2N24, oddTabP2N25, oddTabP2N26, oddTabP2N27,
    oddTabP2N28, oddTabP2N29, oddTabP2N30, oddTabP2N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
