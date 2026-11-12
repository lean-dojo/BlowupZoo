/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P0G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P0G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P0G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P0G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P0G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P0G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P0G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P0G3

/-!
# The odd table kernel on panel `0`

The flags of the `32` nodes of panel `0` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `0`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP0 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 0 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP0N0, oddTabFlagP0N1, oddTabFlagP0N2, oddTabFlagP0N3,
    oddTabFlagP0N4, oddTabFlagP0N5, oddTabFlagP0N6, oddTabFlagP0N7,
    oddTabFlagP0N8, oddTabFlagP0N9, oddTabFlagP0N10, oddTabFlagP0N11,
    oddTabFlagP0N12, oddTabFlagP0N13, oddTabFlagP0N14, oddTabFlagP0N15,
    oddTabFlagP0N16, oddTabFlagP0N17, oddTabFlagP0N18, oddTabFlagP0N19,
    oddTabFlagP0N20, oddTabFlagP0N21, oddTabFlagP0N22, oddTabFlagP0N23,
    oddTabFlagP0N24, oddTabFlagP0N25, oddTabFlagP0N26, oddTabFlagP0N27,
    oddTabFlagP0N28, oddTabFlagP0N29, oddTabFlagP0N30, oddTabFlagP0N31]

/-- The pair rows of the `32` nodes of panel `0` with the node weights, plus the bias. -/
def oddTabPanelLitP0 : ℕ := precomputed% 20800 0xfc8e6007240a083e
  computed_nat% (Int.toNat (
      (gramNodeWeight 0 0 : ℤ) * pairsWide 650 oddTabLitP0N0 +
      (gramNodeWeight 0 1 : ℤ) * pairsWide 650 oddTabLitP0N1 +
      (gramNodeWeight 0 2 : ℤ) * pairsWide 650 oddTabLitP0N2 +
      (gramNodeWeight 0 3 : ℤ) * pairsWide 650 oddTabLitP0N3 +
      (gramNodeWeight 0 4 : ℤ) * pairsWide 650 oddTabLitP0N4 +
      (gramNodeWeight 0 5 : ℤ) * pairsWide 650 oddTabLitP0N5 +
      (gramNodeWeight 0 6 : ℤ) * pairsWide 650 oddTabLitP0N6 +
      (gramNodeWeight 0 7 : ℤ) * pairsWide 650 oddTabLitP0N7 +
      (gramNodeWeight 0 8 : ℤ) * pairsWide 650 oddTabLitP0N8 +
      (gramNodeWeight 0 9 : ℤ) * pairsWide 650 oddTabLitP0N9 +
      (gramNodeWeight 0 10 : ℤ) * pairsWide 650 oddTabLitP0N10 +
      (gramNodeWeight 0 11 : ℤ) * pairsWide 650 oddTabLitP0N11 +
      (gramNodeWeight 0 12 : ℤ) * pairsWide 650 oddTabLitP0N12 +
      (gramNodeWeight 0 13 : ℤ) * pairsWide 650 oddTabLitP0N13 +
      (gramNodeWeight 0 14 : ℤ) * pairsWide 650 oddTabLitP0N14 +
      (gramNodeWeight 0 15 : ℤ) * pairsWide 650 oddTabLitP0N15 +
      (gramNodeWeight 0 16 : ℤ) * pairsWide 650 oddTabLitP0N16 +
      (gramNodeWeight 0 17 : ℤ) * pairsWide 650 oddTabLitP0N17 +
      (gramNodeWeight 0 18 : ℤ) * pairsWide 650 oddTabLitP0N18 +
      (gramNodeWeight 0 19 : ℤ) * pairsWide 650 oddTabLitP0N19 +
      (gramNodeWeight 0 20 : ℤ) * pairsWide 650 oddTabLitP0N20 +
      (gramNodeWeight 0 21 : ℤ) * pairsWide 650 oddTabLitP0N21 +
      (gramNodeWeight 0 22 : ℤ) * pairsWide 650 oddTabLitP0N22 +
      (gramNodeWeight 0 23 : ℤ) * pairsWide 650 oddTabLitP0N23 +
      (gramNodeWeight 0 24 : ℤ) * pairsWide 650 oddTabLitP0N24 +
      (gramNodeWeight 0 25 : ℤ) * pairsWide 650 oddTabLitP0N25 +
      (gramNodeWeight 0 26 : ℤ) * pairsWide 650 oddTabLitP0N26 +
      (gramNodeWeight 0 27 : ℤ) * pairsWide 650 oddTabLitP0N27 +
      (gramNodeWeight 0 28 : ℤ) * pairsWide 650 oddTabLitP0N28 +
      (gramNodeWeight 0 29 : ℤ) * pairsWide 650 oddTabLitP0N29 +
      (gramNodeWeight 0 30 : ℤ) * pairsWide 650 oddTabLitP0N30 +
      (gramNodeWeight 0 31 : ℤ) * pairsWide 650 oddTabLitP0N31 +
      zBias 256 650))

/-- The panel `0` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP0 : (oddTabPanelLitP0 : ℤ) = oddTabPanelSum 0 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP0N0, oddTabP0N1, oddTabP0N2, oddTabP0N3,
    oddTabP0N4, oddTabP0N5, oddTabP0N6, oddTabP0N7,
    oddTabP0N8, oddTabP0N9, oddTabP0N10, oddTabP0N11,
    oddTabP0N12, oddTabP0N13, oddTabP0N14, oddTabP0N15,
    oddTabP0N16, oddTabP0N17, oddTabP0N18, oddTabP0N19,
    oddTabP0N20, oddTabP0N21, oddTabP0N22, oddTabP0N23,
    oddTabP0N24, oddTabP0N25, oddTabP0N26, oddTabP0N27,
    oddTabP0N28, oddTabP0N29, oddTabP0N30, oddTabP0N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
