/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P27G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P27G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P27G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P27G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P27G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P27G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P27G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P27G3

/-!
# The odd table kernel on panel `27`

The flags of the `32` nodes of panel `27` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `27`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP27 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 27 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP27N0, oddTabFlagP27N1, oddTabFlagP27N2, oddTabFlagP27N3,
    oddTabFlagP27N4, oddTabFlagP27N5, oddTabFlagP27N6, oddTabFlagP27N7,
    oddTabFlagP27N8, oddTabFlagP27N9, oddTabFlagP27N10, oddTabFlagP27N11,
    oddTabFlagP27N12, oddTabFlagP27N13, oddTabFlagP27N14, oddTabFlagP27N15,
    oddTabFlagP27N16, oddTabFlagP27N17, oddTabFlagP27N18, oddTabFlagP27N19,
    oddTabFlagP27N20, oddTabFlagP27N21, oddTabFlagP27N22, oddTabFlagP27N23,
    oddTabFlagP27N24, oddTabFlagP27N25, oddTabFlagP27N26, oddTabFlagP27N27,
    oddTabFlagP27N28, oddTabFlagP27N29, oddTabFlagP27N30, oddTabFlagP27N31]

/-- The pair rows of the `32` nodes of panel `27` with the node weights, plus the bias. -/
def oddTabPanelLitP27 : ℕ := precomputed% 20800 0x9edf99937aa9dd10
  computed_nat% (Int.toNat (
      (gramNodeWeight 27 0 : ℤ) * pairsWide 650 oddTabLitP27N0 +
      (gramNodeWeight 27 1 : ℤ) * pairsWide 650 oddTabLitP27N1 +
      (gramNodeWeight 27 2 : ℤ) * pairsWide 650 oddTabLitP27N2 +
      (gramNodeWeight 27 3 : ℤ) * pairsWide 650 oddTabLitP27N3 +
      (gramNodeWeight 27 4 : ℤ) * pairsWide 650 oddTabLitP27N4 +
      (gramNodeWeight 27 5 : ℤ) * pairsWide 650 oddTabLitP27N5 +
      (gramNodeWeight 27 6 : ℤ) * pairsWide 650 oddTabLitP27N6 +
      (gramNodeWeight 27 7 : ℤ) * pairsWide 650 oddTabLitP27N7 +
      (gramNodeWeight 27 8 : ℤ) * pairsWide 650 oddTabLitP27N8 +
      (gramNodeWeight 27 9 : ℤ) * pairsWide 650 oddTabLitP27N9 +
      (gramNodeWeight 27 10 : ℤ) * pairsWide 650 oddTabLitP27N10 +
      (gramNodeWeight 27 11 : ℤ) * pairsWide 650 oddTabLitP27N11 +
      (gramNodeWeight 27 12 : ℤ) * pairsWide 650 oddTabLitP27N12 +
      (gramNodeWeight 27 13 : ℤ) * pairsWide 650 oddTabLitP27N13 +
      (gramNodeWeight 27 14 : ℤ) * pairsWide 650 oddTabLitP27N14 +
      (gramNodeWeight 27 15 : ℤ) * pairsWide 650 oddTabLitP27N15 +
      (gramNodeWeight 27 16 : ℤ) * pairsWide 650 oddTabLitP27N16 +
      (gramNodeWeight 27 17 : ℤ) * pairsWide 650 oddTabLitP27N17 +
      (gramNodeWeight 27 18 : ℤ) * pairsWide 650 oddTabLitP27N18 +
      (gramNodeWeight 27 19 : ℤ) * pairsWide 650 oddTabLitP27N19 +
      (gramNodeWeight 27 20 : ℤ) * pairsWide 650 oddTabLitP27N20 +
      (gramNodeWeight 27 21 : ℤ) * pairsWide 650 oddTabLitP27N21 +
      (gramNodeWeight 27 22 : ℤ) * pairsWide 650 oddTabLitP27N22 +
      (gramNodeWeight 27 23 : ℤ) * pairsWide 650 oddTabLitP27N23 +
      (gramNodeWeight 27 24 : ℤ) * pairsWide 650 oddTabLitP27N24 +
      (gramNodeWeight 27 25 : ℤ) * pairsWide 650 oddTabLitP27N25 +
      (gramNodeWeight 27 26 : ℤ) * pairsWide 650 oddTabLitP27N26 +
      (gramNodeWeight 27 27 : ℤ) * pairsWide 650 oddTabLitP27N27 +
      (gramNodeWeight 27 28 : ℤ) * pairsWide 650 oddTabLitP27N28 +
      (gramNodeWeight 27 29 : ℤ) * pairsWide 650 oddTabLitP27N29 +
      (gramNodeWeight 27 30 : ℤ) * pairsWide 650 oddTabLitP27N30 +
      (gramNodeWeight 27 31 : ℤ) * pairsWide 650 oddTabLitP27N31 +
      zBias 256 650))

/-- The panel `27` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP27 : (oddTabPanelLitP27 : ℤ) = oddTabPanelSum 27 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP27N0, oddTabP27N1, oddTabP27N2, oddTabP27N3,
    oddTabP27N4, oddTabP27N5, oddTabP27N6, oddTabP27N7,
    oddTabP27N8, oddTabP27N9, oddTabP27N10, oddTabP27N11,
    oddTabP27N12, oddTabP27N13, oddTabP27N14, oddTabP27N15,
    oddTabP27N16, oddTabP27N17, oddTabP27N18, oddTabP27N19,
    oddTabP27N20, oddTabP27N21, oddTabP27N22, oddTabP27N23,
    oddTabP27N24, oddTabP27N25, oddTabP27N26, oddTabP27N27,
    oddTabP27N28, oddTabP27N29, oddTabP27N30, oddTabP27N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
