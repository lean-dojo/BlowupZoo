/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P13G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P13G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P13G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P13G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P13G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P13G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P13G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P13G3

/-!
# The odd table kernel on panel `13`

The flags of the `32` nodes of panel `13` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `13`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP13 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 13 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP13N0, oddTabFlagP13N1, oddTabFlagP13N2, oddTabFlagP13N3,
    oddTabFlagP13N4, oddTabFlagP13N5, oddTabFlagP13N6, oddTabFlagP13N7,
    oddTabFlagP13N8, oddTabFlagP13N9, oddTabFlagP13N10, oddTabFlagP13N11,
    oddTabFlagP13N12, oddTabFlagP13N13, oddTabFlagP13N14, oddTabFlagP13N15,
    oddTabFlagP13N16, oddTabFlagP13N17, oddTabFlagP13N18, oddTabFlagP13N19,
    oddTabFlagP13N20, oddTabFlagP13N21, oddTabFlagP13N22, oddTabFlagP13N23,
    oddTabFlagP13N24, oddTabFlagP13N25, oddTabFlagP13N26, oddTabFlagP13N27,
    oddTabFlagP13N28, oddTabFlagP13N29, oddTabFlagP13N30, oddTabFlagP13N31]

/-- The pair rows of the `32` nodes of panel `13` with the node weights, plus the bias. -/
def oddTabPanelLitP13 : ℕ := precomputed% 20800 0x9dab1b43d6b9e9f6
  computed_nat% (Int.toNat (
      (gramNodeWeight 13 0 : ℤ) * pairsWide 650 oddTabLitP13N0 +
      (gramNodeWeight 13 1 : ℤ) * pairsWide 650 oddTabLitP13N1 +
      (gramNodeWeight 13 2 : ℤ) * pairsWide 650 oddTabLitP13N2 +
      (gramNodeWeight 13 3 : ℤ) * pairsWide 650 oddTabLitP13N3 +
      (gramNodeWeight 13 4 : ℤ) * pairsWide 650 oddTabLitP13N4 +
      (gramNodeWeight 13 5 : ℤ) * pairsWide 650 oddTabLitP13N5 +
      (gramNodeWeight 13 6 : ℤ) * pairsWide 650 oddTabLitP13N6 +
      (gramNodeWeight 13 7 : ℤ) * pairsWide 650 oddTabLitP13N7 +
      (gramNodeWeight 13 8 : ℤ) * pairsWide 650 oddTabLitP13N8 +
      (gramNodeWeight 13 9 : ℤ) * pairsWide 650 oddTabLitP13N9 +
      (gramNodeWeight 13 10 : ℤ) * pairsWide 650 oddTabLitP13N10 +
      (gramNodeWeight 13 11 : ℤ) * pairsWide 650 oddTabLitP13N11 +
      (gramNodeWeight 13 12 : ℤ) * pairsWide 650 oddTabLitP13N12 +
      (gramNodeWeight 13 13 : ℤ) * pairsWide 650 oddTabLitP13N13 +
      (gramNodeWeight 13 14 : ℤ) * pairsWide 650 oddTabLitP13N14 +
      (gramNodeWeight 13 15 : ℤ) * pairsWide 650 oddTabLitP13N15 +
      (gramNodeWeight 13 16 : ℤ) * pairsWide 650 oddTabLitP13N16 +
      (gramNodeWeight 13 17 : ℤ) * pairsWide 650 oddTabLitP13N17 +
      (gramNodeWeight 13 18 : ℤ) * pairsWide 650 oddTabLitP13N18 +
      (gramNodeWeight 13 19 : ℤ) * pairsWide 650 oddTabLitP13N19 +
      (gramNodeWeight 13 20 : ℤ) * pairsWide 650 oddTabLitP13N20 +
      (gramNodeWeight 13 21 : ℤ) * pairsWide 650 oddTabLitP13N21 +
      (gramNodeWeight 13 22 : ℤ) * pairsWide 650 oddTabLitP13N22 +
      (gramNodeWeight 13 23 : ℤ) * pairsWide 650 oddTabLitP13N23 +
      (gramNodeWeight 13 24 : ℤ) * pairsWide 650 oddTabLitP13N24 +
      (gramNodeWeight 13 25 : ℤ) * pairsWide 650 oddTabLitP13N25 +
      (gramNodeWeight 13 26 : ℤ) * pairsWide 650 oddTabLitP13N26 +
      (gramNodeWeight 13 27 : ℤ) * pairsWide 650 oddTabLitP13N27 +
      (gramNodeWeight 13 28 : ℤ) * pairsWide 650 oddTabLitP13N28 +
      (gramNodeWeight 13 29 : ℤ) * pairsWide 650 oddTabLitP13N29 +
      (gramNodeWeight 13 30 : ℤ) * pairsWide 650 oddTabLitP13N30 +
      (gramNodeWeight 13 31 : ℤ) * pairsWide 650 oddTabLitP13N31 +
      zBias 256 650))

/-- The panel `13` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP13 : (oddTabPanelLitP13 : ℤ) = oddTabPanelSum 13 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP13N0, oddTabP13N1, oddTabP13N2, oddTabP13N3,
    oddTabP13N4, oddTabP13N5, oddTabP13N6, oddTabP13N7,
    oddTabP13N8, oddTabP13N9, oddTabP13N10, oddTabP13N11,
    oddTabP13N12, oddTabP13N13, oddTabP13N14, oddTabP13N15,
    oddTabP13N16, oddTabP13N17, oddTabP13N18, oddTabP13N19,
    oddTabP13N20, oddTabP13N21, oddTabP13N22, oddTabP13N23,
    oddTabP13N24, oddTabP13N25, oddTabP13N26, oddTabP13N27,
    oddTabP13N28, oddTabP13N29, oddTabP13N30, oddTabP13N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
