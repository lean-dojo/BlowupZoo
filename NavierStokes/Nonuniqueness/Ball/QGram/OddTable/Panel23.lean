/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P23G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P23G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P23G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P23G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P23G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P23G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P23G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P23G3

/-!
# The odd table kernel on panel `23`

The flags of the `32` nodes of panel `23` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `23`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP23 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 23 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP23N0, oddTabFlagP23N1, oddTabFlagP23N2, oddTabFlagP23N3,
    oddTabFlagP23N4, oddTabFlagP23N5, oddTabFlagP23N6, oddTabFlagP23N7,
    oddTabFlagP23N8, oddTabFlagP23N9, oddTabFlagP23N10, oddTabFlagP23N11,
    oddTabFlagP23N12, oddTabFlagP23N13, oddTabFlagP23N14, oddTabFlagP23N15,
    oddTabFlagP23N16, oddTabFlagP23N17, oddTabFlagP23N18, oddTabFlagP23N19,
    oddTabFlagP23N20, oddTabFlagP23N21, oddTabFlagP23N22, oddTabFlagP23N23,
    oddTabFlagP23N24, oddTabFlagP23N25, oddTabFlagP23N26, oddTabFlagP23N27,
    oddTabFlagP23N28, oddTabFlagP23N29, oddTabFlagP23N30, oddTabFlagP23N31]

/-- The pair rows of the `32` nodes of panel `23` with the node weights, plus the bias. -/
def oddTabPanelLitP23 : ℕ := precomputed% 20800 0xaf5e75dd1633f5df
  computed_nat% (Int.toNat (
      (gramNodeWeight 23 0 : ℤ) * pairsWide 650 oddTabLitP23N0 +
      (gramNodeWeight 23 1 : ℤ) * pairsWide 650 oddTabLitP23N1 +
      (gramNodeWeight 23 2 : ℤ) * pairsWide 650 oddTabLitP23N2 +
      (gramNodeWeight 23 3 : ℤ) * pairsWide 650 oddTabLitP23N3 +
      (gramNodeWeight 23 4 : ℤ) * pairsWide 650 oddTabLitP23N4 +
      (gramNodeWeight 23 5 : ℤ) * pairsWide 650 oddTabLitP23N5 +
      (gramNodeWeight 23 6 : ℤ) * pairsWide 650 oddTabLitP23N6 +
      (gramNodeWeight 23 7 : ℤ) * pairsWide 650 oddTabLitP23N7 +
      (gramNodeWeight 23 8 : ℤ) * pairsWide 650 oddTabLitP23N8 +
      (gramNodeWeight 23 9 : ℤ) * pairsWide 650 oddTabLitP23N9 +
      (gramNodeWeight 23 10 : ℤ) * pairsWide 650 oddTabLitP23N10 +
      (gramNodeWeight 23 11 : ℤ) * pairsWide 650 oddTabLitP23N11 +
      (gramNodeWeight 23 12 : ℤ) * pairsWide 650 oddTabLitP23N12 +
      (gramNodeWeight 23 13 : ℤ) * pairsWide 650 oddTabLitP23N13 +
      (gramNodeWeight 23 14 : ℤ) * pairsWide 650 oddTabLitP23N14 +
      (gramNodeWeight 23 15 : ℤ) * pairsWide 650 oddTabLitP23N15 +
      (gramNodeWeight 23 16 : ℤ) * pairsWide 650 oddTabLitP23N16 +
      (gramNodeWeight 23 17 : ℤ) * pairsWide 650 oddTabLitP23N17 +
      (gramNodeWeight 23 18 : ℤ) * pairsWide 650 oddTabLitP23N18 +
      (gramNodeWeight 23 19 : ℤ) * pairsWide 650 oddTabLitP23N19 +
      (gramNodeWeight 23 20 : ℤ) * pairsWide 650 oddTabLitP23N20 +
      (gramNodeWeight 23 21 : ℤ) * pairsWide 650 oddTabLitP23N21 +
      (gramNodeWeight 23 22 : ℤ) * pairsWide 650 oddTabLitP23N22 +
      (gramNodeWeight 23 23 : ℤ) * pairsWide 650 oddTabLitP23N23 +
      (gramNodeWeight 23 24 : ℤ) * pairsWide 650 oddTabLitP23N24 +
      (gramNodeWeight 23 25 : ℤ) * pairsWide 650 oddTabLitP23N25 +
      (gramNodeWeight 23 26 : ℤ) * pairsWide 650 oddTabLitP23N26 +
      (gramNodeWeight 23 27 : ℤ) * pairsWide 650 oddTabLitP23N27 +
      (gramNodeWeight 23 28 : ℤ) * pairsWide 650 oddTabLitP23N28 +
      (gramNodeWeight 23 29 : ℤ) * pairsWide 650 oddTabLitP23N29 +
      (gramNodeWeight 23 30 : ℤ) * pairsWide 650 oddTabLitP23N30 +
      (gramNodeWeight 23 31 : ℤ) * pairsWide 650 oddTabLitP23N31 +
      zBias 256 650))

/-- The panel `23` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP23 : (oddTabPanelLitP23 : ℤ) = oddTabPanelSum 23 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP23N0, oddTabP23N1, oddTabP23N2, oddTabP23N3,
    oddTabP23N4, oddTabP23N5, oddTabP23N6, oddTabP23N7,
    oddTabP23N8, oddTabP23N9, oddTabP23N10, oddTabP23N11,
    oddTabP23N12, oddTabP23N13, oddTabP23N14, oddTabP23N15,
    oddTabP23N16, oddTabP23N17, oddTabP23N18, oddTabP23N19,
    oddTabP23N20, oddTabP23N21, oddTabP23N22, oddTabP23N23,
    oddTabP23N24, oddTabP23N25, oddTabP23N26, oddTabP23N27,
    oddTabP23N28, oddTabP23N29, oddTabP23N30, oddTabP23N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
