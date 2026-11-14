/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P29G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P29G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P29G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P29G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P29G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P29G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P29G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P29G3

/-!
# The odd table kernel on panel `29`

The flags of the `32` nodes of panel `29` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `29`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP29 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 29 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP29N0, oddTabFlagP29N1, oddTabFlagP29N2, oddTabFlagP29N3,
    oddTabFlagP29N4, oddTabFlagP29N5, oddTabFlagP29N6, oddTabFlagP29N7,
    oddTabFlagP29N8, oddTabFlagP29N9, oddTabFlagP29N10, oddTabFlagP29N11,
    oddTabFlagP29N12, oddTabFlagP29N13, oddTabFlagP29N14, oddTabFlagP29N15,
    oddTabFlagP29N16, oddTabFlagP29N17, oddTabFlagP29N18, oddTabFlagP29N19,
    oddTabFlagP29N20, oddTabFlagP29N21, oddTabFlagP29N22, oddTabFlagP29N23,
    oddTabFlagP29N24, oddTabFlagP29N25, oddTabFlagP29N26, oddTabFlagP29N27,
    oddTabFlagP29N28, oddTabFlagP29N29, oddTabFlagP29N30, oddTabFlagP29N31]

/-- The pair rows of the `32` nodes of panel `29` with the node weights, plus the bias. -/
def oddTabPanelLitP29 : ℕ := precomputed% 20800 0x6463b0aa02b5facb
  computed_nat% (Int.toNat (
      (gramNodeWeight 29 0 : ℤ) * pairsWide 650 oddTabLitP29N0 +
      (gramNodeWeight 29 1 : ℤ) * pairsWide 650 oddTabLitP29N1 +
      (gramNodeWeight 29 2 : ℤ) * pairsWide 650 oddTabLitP29N2 +
      (gramNodeWeight 29 3 : ℤ) * pairsWide 650 oddTabLitP29N3 +
      (gramNodeWeight 29 4 : ℤ) * pairsWide 650 oddTabLitP29N4 +
      (gramNodeWeight 29 5 : ℤ) * pairsWide 650 oddTabLitP29N5 +
      (gramNodeWeight 29 6 : ℤ) * pairsWide 650 oddTabLitP29N6 +
      (gramNodeWeight 29 7 : ℤ) * pairsWide 650 oddTabLitP29N7 +
      (gramNodeWeight 29 8 : ℤ) * pairsWide 650 oddTabLitP29N8 +
      (gramNodeWeight 29 9 : ℤ) * pairsWide 650 oddTabLitP29N9 +
      (gramNodeWeight 29 10 : ℤ) * pairsWide 650 oddTabLitP29N10 +
      (gramNodeWeight 29 11 : ℤ) * pairsWide 650 oddTabLitP29N11 +
      (gramNodeWeight 29 12 : ℤ) * pairsWide 650 oddTabLitP29N12 +
      (gramNodeWeight 29 13 : ℤ) * pairsWide 650 oddTabLitP29N13 +
      (gramNodeWeight 29 14 : ℤ) * pairsWide 650 oddTabLitP29N14 +
      (gramNodeWeight 29 15 : ℤ) * pairsWide 650 oddTabLitP29N15 +
      (gramNodeWeight 29 16 : ℤ) * pairsWide 650 oddTabLitP29N16 +
      (gramNodeWeight 29 17 : ℤ) * pairsWide 650 oddTabLitP29N17 +
      (gramNodeWeight 29 18 : ℤ) * pairsWide 650 oddTabLitP29N18 +
      (gramNodeWeight 29 19 : ℤ) * pairsWide 650 oddTabLitP29N19 +
      (gramNodeWeight 29 20 : ℤ) * pairsWide 650 oddTabLitP29N20 +
      (gramNodeWeight 29 21 : ℤ) * pairsWide 650 oddTabLitP29N21 +
      (gramNodeWeight 29 22 : ℤ) * pairsWide 650 oddTabLitP29N22 +
      (gramNodeWeight 29 23 : ℤ) * pairsWide 650 oddTabLitP29N23 +
      (gramNodeWeight 29 24 : ℤ) * pairsWide 650 oddTabLitP29N24 +
      (gramNodeWeight 29 25 : ℤ) * pairsWide 650 oddTabLitP29N25 +
      (gramNodeWeight 29 26 : ℤ) * pairsWide 650 oddTabLitP29N26 +
      (gramNodeWeight 29 27 : ℤ) * pairsWide 650 oddTabLitP29N27 +
      (gramNodeWeight 29 28 : ℤ) * pairsWide 650 oddTabLitP29N28 +
      (gramNodeWeight 29 29 : ℤ) * pairsWide 650 oddTabLitP29N29 +
      (gramNodeWeight 29 30 : ℤ) * pairsWide 650 oddTabLitP29N30 +
      (gramNodeWeight 29 31 : ℤ) * pairsWide 650 oddTabLitP29N31 +
      zBias 256 650))

/-- The panel `29` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP29 : (oddTabPanelLitP29 : ℤ) = oddTabPanelSum 29 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP29N0, oddTabP29N1, oddTabP29N2, oddTabP29N3,
    oddTabP29N4, oddTabP29N5, oddTabP29N6, oddTabP29N7,
    oddTabP29N8, oddTabP29N9, oddTabP29N10, oddTabP29N11,
    oddTabP29N12, oddTabP29N13, oddTabP29N14, oddTabP29N15,
    oddTabP29N16, oddTabP29N17, oddTabP29N18, oddTabP29N19,
    oddTabP29N20, oddTabP29N21, oddTabP29N22, oddTabP29N23,
    oddTabP29N24, oddTabP29N25, oddTabP29N26, oddTabP29N27,
    oddTabP29N28, oddTabP29N29, oddTabP29N30, oddTabP29N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
