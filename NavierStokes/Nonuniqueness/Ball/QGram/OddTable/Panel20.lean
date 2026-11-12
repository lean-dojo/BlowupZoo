/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P20G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P20G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P20G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P20G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P20G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P20G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P20G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P20G3

/-!
# The odd table kernel on panel `20`

The flags of the `32` nodes of panel `20` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `20`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP20 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 20 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP20N0, oddTabFlagP20N1, oddTabFlagP20N2, oddTabFlagP20N3,
    oddTabFlagP20N4, oddTabFlagP20N5, oddTabFlagP20N6, oddTabFlagP20N7,
    oddTabFlagP20N8, oddTabFlagP20N9, oddTabFlagP20N10, oddTabFlagP20N11,
    oddTabFlagP20N12, oddTabFlagP20N13, oddTabFlagP20N14, oddTabFlagP20N15,
    oddTabFlagP20N16, oddTabFlagP20N17, oddTabFlagP20N18, oddTabFlagP20N19,
    oddTabFlagP20N20, oddTabFlagP20N21, oddTabFlagP20N22, oddTabFlagP20N23,
    oddTabFlagP20N24, oddTabFlagP20N25, oddTabFlagP20N26, oddTabFlagP20N27,
    oddTabFlagP20N28, oddTabFlagP20N29, oddTabFlagP20N30, oddTabFlagP20N31]

/-- The pair rows of the `32` nodes of panel `20` with the node weights, plus the bias. -/
def oddTabPanelLitP20 : ℕ := precomputed% 20800 0xece3cb8ff135e805
  computed_nat% (Int.toNat (
      (gramNodeWeight 20 0 : ℤ) * pairsWide 650 oddTabLitP20N0 +
      (gramNodeWeight 20 1 : ℤ) * pairsWide 650 oddTabLitP20N1 +
      (gramNodeWeight 20 2 : ℤ) * pairsWide 650 oddTabLitP20N2 +
      (gramNodeWeight 20 3 : ℤ) * pairsWide 650 oddTabLitP20N3 +
      (gramNodeWeight 20 4 : ℤ) * pairsWide 650 oddTabLitP20N4 +
      (gramNodeWeight 20 5 : ℤ) * pairsWide 650 oddTabLitP20N5 +
      (gramNodeWeight 20 6 : ℤ) * pairsWide 650 oddTabLitP20N6 +
      (gramNodeWeight 20 7 : ℤ) * pairsWide 650 oddTabLitP20N7 +
      (gramNodeWeight 20 8 : ℤ) * pairsWide 650 oddTabLitP20N8 +
      (gramNodeWeight 20 9 : ℤ) * pairsWide 650 oddTabLitP20N9 +
      (gramNodeWeight 20 10 : ℤ) * pairsWide 650 oddTabLitP20N10 +
      (gramNodeWeight 20 11 : ℤ) * pairsWide 650 oddTabLitP20N11 +
      (gramNodeWeight 20 12 : ℤ) * pairsWide 650 oddTabLitP20N12 +
      (gramNodeWeight 20 13 : ℤ) * pairsWide 650 oddTabLitP20N13 +
      (gramNodeWeight 20 14 : ℤ) * pairsWide 650 oddTabLitP20N14 +
      (gramNodeWeight 20 15 : ℤ) * pairsWide 650 oddTabLitP20N15 +
      (gramNodeWeight 20 16 : ℤ) * pairsWide 650 oddTabLitP20N16 +
      (gramNodeWeight 20 17 : ℤ) * pairsWide 650 oddTabLitP20N17 +
      (gramNodeWeight 20 18 : ℤ) * pairsWide 650 oddTabLitP20N18 +
      (gramNodeWeight 20 19 : ℤ) * pairsWide 650 oddTabLitP20N19 +
      (gramNodeWeight 20 20 : ℤ) * pairsWide 650 oddTabLitP20N20 +
      (gramNodeWeight 20 21 : ℤ) * pairsWide 650 oddTabLitP20N21 +
      (gramNodeWeight 20 22 : ℤ) * pairsWide 650 oddTabLitP20N22 +
      (gramNodeWeight 20 23 : ℤ) * pairsWide 650 oddTabLitP20N23 +
      (gramNodeWeight 20 24 : ℤ) * pairsWide 650 oddTabLitP20N24 +
      (gramNodeWeight 20 25 : ℤ) * pairsWide 650 oddTabLitP20N25 +
      (gramNodeWeight 20 26 : ℤ) * pairsWide 650 oddTabLitP20N26 +
      (gramNodeWeight 20 27 : ℤ) * pairsWide 650 oddTabLitP20N27 +
      (gramNodeWeight 20 28 : ℤ) * pairsWide 650 oddTabLitP20N28 +
      (gramNodeWeight 20 29 : ℤ) * pairsWide 650 oddTabLitP20N29 +
      (gramNodeWeight 20 30 : ℤ) * pairsWide 650 oddTabLitP20N30 +
      (gramNodeWeight 20 31 : ℤ) * pairsWide 650 oddTabLitP20N31 +
      zBias 256 650))

/-- The panel `20` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP20 : (oddTabPanelLitP20 : ℤ) = oddTabPanelSum 20 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP20N0, oddTabP20N1, oddTabP20N2, oddTabP20N3,
    oddTabP20N4, oddTabP20N5, oddTabP20N6, oddTabP20N7,
    oddTabP20N8, oddTabP20N9, oddTabP20N10, oddTabP20N11,
    oddTabP20N12, oddTabP20N13, oddTabP20N14, oddTabP20N15,
    oddTabP20N16, oddTabP20N17, oddTabP20N18, oddTabP20N19,
    oddTabP20N20, oddTabP20N21, oddTabP20N22, oddTabP20N23,
    oddTabP20N24, oddTabP20N25, oddTabP20N26, oddTabP20N27,
    oddTabP20N28, oddTabP20N29, oddTabP20N30, oddTabP20N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
