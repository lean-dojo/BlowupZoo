/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P6G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P6G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P6G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P6G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P6G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P6G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P6G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P6G3

/-!
# The odd table kernel on panel `6`

The flags of the `32` nodes of panel `6` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `6`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP6 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 6 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP6N0, oddTabFlagP6N1, oddTabFlagP6N2, oddTabFlagP6N3,
    oddTabFlagP6N4, oddTabFlagP6N5, oddTabFlagP6N6, oddTabFlagP6N7,
    oddTabFlagP6N8, oddTabFlagP6N9, oddTabFlagP6N10, oddTabFlagP6N11,
    oddTabFlagP6N12, oddTabFlagP6N13, oddTabFlagP6N14, oddTabFlagP6N15,
    oddTabFlagP6N16, oddTabFlagP6N17, oddTabFlagP6N18, oddTabFlagP6N19,
    oddTabFlagP6N20, oddTabFlagP6N21, oddTabFlagP6N22, oddTabFlagP6N23,
    oddTabFlagP6N24, oddTabFlagP6N25, oddTabFlagP6N26, oddTabFlagP6N27,
    oddTabFlagP6N28, oddTabFlagP6N29, oddTabFlagP6N30, oddTabFlagP6N31]

/-- The pair rows of the `32` nodes of panel `6` with the node weights, plus the bias. -/
def oddTabPanelLitP6 : ℕ := precomputed% 20800 0x034e6a3663f9d659
  computed_nat% (Int.toNat (
      (gramNodeWeight 6 0 : ℤ) * pairsWide 650 oddTabLitP6N0 +
      (gramNodeWeight 6 1 : ℤ) * pairsWide 650 oddTabLitP6N1 +
      (gramNodeWeight 6 2 : ℤ) * pairsWide 650 oddTabLitP6N2 +
      (gramNodeWeight 6 3 : ℤ) * pairsWide 650 oddTabLitP6N3 +
      (gramNodeWeight 6 4 : ℤ) * pairsWide 650 oddTabLitP6N4 +
      (gramNodeWeight 6 5 : ℤ) * pairsWide 650 oddTabLitP6N5 +
      (gramNodeWeight 6 6 : ℤ) * pairsWide 650 oddTabLitP6N6 +
      (gramNodeWeight 6 7 : ℤ) * pairsWide 650 oddTabLitP6N7 +
      (gramNodeWeight 6 8 : ℤ) * pairsWide 650 oddTabLitP6N8 +
      (gramNodeWeight 6 9 : ℤ) * pairsWide 650 oddTabLitP6N9 +
      (gramNodeWeight 6 10 : ℤ) * pairsWide 650 oddTabLitP6N10 +
      (gramNodeWeight 6 11 : ℤ) * pairsWide 650 oddTabLitP6N11 +
      (gramNodeWeight 6 12 : ℤ) * pairsWide 650 oddTabLitP6N12 +
      (gramNodeWeight 6 13 : ℤ) * pairsWide 650 oddTabLitP6N13 +
      (gramNodeWeight 6 14 : ℤ) * pairsWide 650 oddTabLitP6N14 +
      (gramNodeWeight 6 15 : ℤ) * pairsWide 650 oddTabLitP6N15 +
      (gramNodeWeight 6 16 : ℤ) * pairsWide 650 oddTabLitP6N16 +
      (gramNodeWeight 6 17 : ℤ) * pairsWide 650 oddTabLitP6N17 +
      (gramNodeWeight 6 18 : ℤ) * pairsWide 650 oddTabLitP6N18 +
      (gramNodeWeight 6 19 : ℤ) * pairsWide 650 oddTabLitP6N19 +
      (gramNodeWeight 6 20 : ℤ) * pairsWide 650 oddTabLitP6N20 +
      (gramNodeWeight 6 21 : ℤ) * pairsWide 650 oddTabLitP6N21 +
      (gramNodeWeight 6 22 : ℤ) * pairsWide 650 oddTabLitP6N22 +
      (gramNodeWeight 6 23 : ℤ) * pairsWide 650 oddTabLitP6N23 +
      (gramNodeWeight 6 24 : ℤ) * pairsWide 650 oddTabLitP6N24 +
      (gramNodeWeight 6 25 : ℤ) * pairsWide 650 oddTabLitP6N25 +
      (gramNodeWeight 6 26 : ℤ) * pairsWide 650 oddTabLitP6N26 +
      (gramNodeWeight 6 27 : ℤ) * pairsWide 650 oddTabLitP6N27 +
      (gramNodeWeight 6 28 : ℤ) * pairsWide 650 oddTabLitP6N28 +
      (gramNodeWeight 6 29 : ℤ) * pairsWide 650 oddTabLitP6N29 +
      (gramNodeWeight 6 30 : ℤ) * pairsWide 650 oddTabLitP6N30 +
      (gramNodeWeight 6 31 : ℤ) * pairsWide 650 oddTabLitP6N31 +
      zBias 256 650))

/-- The panel `6` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP6 : (oddTabPanelLitP6 : ℤ) = oddTabPanelSum 6 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP6N0, oddTabP6N1, oddTabP6N2, oddTabP6N3,
    oddTabP6N4, oddTabP6N5, oddTabP6N6, oddTabP6N7,
    oddTabP6N8, oddTabP6N9, oddTabP6N10, oddTabP6N11,
    oddTabP6N12, oddTabP6N13, oddTabP6N14, oddTabP6N15,
    oddTabP6N16, oddTabP6N17, oddTabP6N18, oddTabP6N19,
    oddTabP6N20, oddTabP6N21, oddTabP6N22, oddTabP6N23,
    oddTabP6N24, oddTabP6N25, oddTabP6N26, oddTabP6N27,
    oddTabP6N28, oddTabP6N29, oddTabP6N30, oddTabP6N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
