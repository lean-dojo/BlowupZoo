/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P19G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P19G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P19G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P19G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P19G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P19G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P19G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P19G3

/-!
# The odd table kernel on panel `19`

The flags of the `32` nodes of panel `19` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `19`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP19 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 19 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP19N0, oddTabFlagP19N1, oddTabFlagP19N2, oddTabFlagP19N3,
    oddTabFlagP19N4, oddTabFlagP19N5, oddTabFlagP19N6, oddTabFlagP19N7,
    oddTabFlagP19N8, oddTabFlagP19N9, oddTabFlagP19N10, oddTabFlagP19N11,
    oddTabFlagP19N12, oddTabFlagP19N13, oddTabFlagP19N14, oddTabFlagP19N15,
    oddTabFlagP19N16, oddTabFlagP19N17, oddTabFlagP19N18, oddTabFlagP19N19,
    oddTabFlagP19N20, oddTabFlagP19N21, oddTabFlagP19N22, oddTabFlagP19N23,
    oddTabFlagP19N24, oddTabFlagP19N25, oddTabFlagP19N26, oddTabFlagP19N27,
    oddTabFlagP19N28, oddTabFlagP19N29, oddTabFlagP19N30, oddTabFlagP19N31]

/-- The pair rows of the `32` nodes of panel `19` with the node weights, plus the bias. -/
def oddTabPanelLitP19 : ℕ := precomputed% 20800 0x54aef3b0b2879f6a
  computed_nat% (Int.toNat (
      (gramNodeWeight 19 0 : ℤ) * pairsWide 650 oddTabLitP19N0 +
      (gramNodeWeight 19 1 : ℤ) * pairsWide 650 oddTabLitP19N1 +
      (gramNodeWeight 19 2 : ℤ) * pairsWide 650 oddTabLitP19N2 +
      (gramNodeWeight 19 3 : ℤ) * pairsWide 650 oddTabLitP19N3 +
      (gramNodeWeight 19 4 : ℤ) * pairsWide 650 oddTabLitP19N4 +
      (gramNodeWeight 19 5 : ℤ) * pairsWide 650 oddTabLitP19N5 +
      (gramNodeWeight 19 6 : ℤ) * pairsWide 650 oddTabLitP19N6 +
      (gramNodeWeight 19 7 : ℤ) * pairsWide 650 oddTabLitP19N7 +
      (gramNodeWeight 19 8 : ℤ) * pairsWide 650 oddTabLitP19N8 +
      (gramNodeWeight 19 9 : ℤ) * pairsWide 650 oddTabLitP19N9 +
      (gramNodeWeight 19 10 : ℤ) * pairsWide 650 oddTabLitP19N10 +
      (gramNodeWeight 19 11 : ℤ) * pairsWide 650 oddTabLitP19N11 +
      (gramNodeWeight 19 12 : ℤ) * pairsWide 650 oddTabLitP19N12 +
      (gramNodeWeight 19 13 : ℤ) * pairsWide 650 oddTabLitP19N13 +
      (gramNodeWeight 19 14 : ℤ) * pairsWide 650 oddTabLitP19N14 +
      (gramNodeWeight 19 15 : ℤ) * pairsWide 650 oddTabLitP19N15 +
      (gramNodeWeight 19 16 : ℤ) * pairsWide 650 oddTabLitP19N16 +
      (gramNodeWeight 19 17 : ℤ) * pairsWide 650 oddTabLitP19N17 +
      (gramNodeWeight 19 18 : ℤ) * pairsWide 650 oddTabLitP19N18 +
      (gramNodeWeight 19 19 : ℤ) * pairsWide 650 oddTabLitP19N19 +
      (gramNodeWeight 19 20 : ℤ) * pairsWide 650 oddTabLitP19N20 +
      (gramNodeWeight 19 21 : ℤ) * pairsWide 650 oddTabLitP19N21 +
      (gramNodeWeight 19 22 : ℤ) * pairsWide 650 oddTabLitP19N22 +
      (gramNodeWeight 19 23 : ℤ) * pairsWide 650 oddTabLitP19N23 +
      (gramNodeWeight 19 24 : ℤ) * pairsWide 650 oddTabLitP19N24 +
      (gramNodeWeight 19 25 : ℤ) * pairsWide 650 oddTabLitP19N25 +
      (gramNodeWeight 19 26 : ℤ) * pairsWide 650 oddTabLitP19N26 +
      (gramNodeWeight 19 27 : ℤ) * pairsWide 650 oddTabLitP19N27 +
      (gramNodeWeight 19 28 : ℤ) * pairsWide 650 oddTabLitP19N28 +
      (gramNodeWeight 19 29 : ℤ) * pairsWide 650 oddTabLitP19N29 +
      (gramNodeWeight 19 30 : ℤ) * pairsWide 650 oddTabLitP19N30 +
      (gramNodeWeight 19 31 : ℤ) * pairsWide 650 oddTabLitP19N31 +
      zBias 256 650))

/-- The panel `19` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP19 : (oddTabPanelLitP19 : ℤ) = oddTabPanelSum 19 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP19N0, oddTabP19N1, oddTabP19N2, oddTabP19N3,
    oddTabP19N4, oddTabP19N5, oddTabP19N6, oddTabP19N7,
    oddTabP19N8, oddTabP19N9, oddTabP19N10, oddTabP19N11,
    oddTabP19N12, oddTabP19N13, oddTabP19N14, oddTabP19N15,
    oddTabP19N16, oddTabP19N17, oddTabP19N18, oddTabP19N19,
    oddTabP19N20, oddTabP19N21, oddTabP19N22, oddTabP19N23,
    oddTabP19N24, oddTabP19N25, oddTabP19N26, oddTabP19N27,
    oddTabP19N28, oddTabP19N29, oddTabP19N30, oddTabP19N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
