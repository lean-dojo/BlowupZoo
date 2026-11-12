/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P15G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P15G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P15G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P15G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P15G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P15G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P15G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P15G3

/-!
# The odd table kernel on panel `15`

The flags of the `32` nodes of panel `15` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `15`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP15 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 15 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP15N0, oddTabFlagP15N1, oddTabFlagP15N2, oddTabFlagP15N3,
    oddTabFlagP15N4, oddTabFlagP15N5, oddTabFlagP15N6, oddTabFlagP15N7,
    oddTabFlagP15N8, oddTabFlagP15N9, oddTabFlagP15N10, oddTabFlagP15N11,
    oddTabFlagP15N12, oddTabFlagP15N13, oddTabFlagP15N14, oddTabFlagP15N15,
    oddTabFlagP15N16, oddTabFlagP15N17, oddTabFlagP15N18, oddTabFlagP15N19,
    oddTabFlagP15N20, oddTabFlagP15N21, oddTabFlagP15N22, oddTabFlagP15N23,
    oddTabFlagP15N24, oddTabFlagP15N25, oddTabFlagP15N26, oddTabFlagP15N27,
    oddTabFlagP15N28, oddTabFlagP15N29, oddTabFlagP15N30, oddTabFlagP15N31]

/-- The pair rows of the `32` nodes of panel `15` with the node weights, plus the bias. -/
def oddTabPanelLitP15 : ℕ := precomputed% 20800 0x4ac408c9e1db2fba
  computed_nat% (Int.toNat (
      (gramNodeWeight 15 0 : ℤ) * pairsWide 650 oddTabLitP15N0 +
      (gramNodeWeight 15 1 : ℤ) * pairsWide 650 oddTabLitP15N1 +
      (gramNodeWeight 15 2 : ℤ) * pairsWide 650 oddTabLitP15N2 +
      (gramNodeWeight 15 3 : ℤ) * pairsWide 650 oddTabLitP15N3 +
      (gramNodeWeight 15 4 : ℤ) * pairsWide 650 oddTabLitP15N4 +
      (gramNodeWeight 15 5 : ℤ) * pairsWide 650 oddTabLitP15N5 +
      (gramNodeWeight 15 6 : ℤ) * pairsWide 650 oddTabLitP15N6 +
      (gramNodeWeight 15 7 : ℤ) * pairsWide 650 oddTabLitP15N7 +
      (gramNodeWeight 15 8 : ℤ) * pairsWide 650 oddTabLitP15N8 +
      (gramNodeWeight 15 9 : ℤ) * pairsWide 650 oddTabLitP15N9 +
      (gramNodeWeight 15 10 : ℤ) * pairsWide 650 oddTabLitP15N10 +
      (gramNodeWeight 15 11 : ℤ) * pairsWide 650 oddTabLitP15N11 +
      (gramNodeWeight 15 12 : ℤ) * pairsWide 650 oddTabLitP15N12 +
      (gramNodeWeight 15 13 : ℤ) * pairsWide 650 oddTabLitP15N13 +
      (gramNodeWeight 15 14 : ℤ) * pairsWide 650 oddTabLitP15N14 +
      (gramNodeWeight 15 15 : ℤ) * pairsWide 650 oddTabLitP15N15 +
      (gramNodeWeight 15 16 : ℤ) * pairsWide 650 oddTabLitP15N16 +
      (gramNodeWeight 15 17 : ℤ) * pairsWide 650 oddTabLitP15N17 +
      (gramNodeWeight 15 18 : ℤ) * pairsWide 650 oddTabLitP15N18 +
      (gramNodeWeight 15 19 : ℤ) * pairsWide 650 oddTabLitP15N19 +
      (gramNodeWeight 15 20 : ℤ) * pairsWide 650 oddTabLitP15N20 +
      (gramNodeWeight 15 21 : ℤ) * pairsWide 650 oddTabLitP15N21 +
      (gramNodeWeight 15 22 : ℤ) * pairsWide 650 oddTabLitP15N22 +
      (gramNodeWeight 15 23 : ℤ) * pairsWide 650 oddTabLitP15N23 +
      (gramNodeWeight 15 24 : ℤ) * pairsWide 650 oddTabLitP15N24 +
      (gramNodeWeight 15 25 : ℤ) * pairsWide 650 oddTabLitP15N25 +
      (gramNodeWeight 15 26 : ℤ) * pairsWide 650 oddTabLitP15N26 +
      (gramNodeWeight 15 27 : ℤ) * pairsWide 650 oddTabLitP15N27 +
      (gramNodeWeight 15 28 : ℤ) * pairsWide 650 oddTabLitP15N28 +
      (gramNodeWeight 15 29 : ℤ) * pairsWide 650 oddTabLitP15N29 +
      (gramNodeWeight 15 30 : ℤ) * pairsWide 650 oddTabLitP15N30 +
      (gramNodeWeight 15 31 : ℤ) * pairsWide 650 oddTabLitP15N31 +
      zBias 256 650))

/-- The panel `15` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP15 : (oddTabPanelLitP15 : ℤ) = oddTabPanelSum 15 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP15N0, oddTabP15N1, oddTabP15N2, oddTabP15N3,
    oddTabP15N4, oddTabP15N5, oddTabP15N6, oddTabP15N7,
    oddTabP15N8, oddTabP15N9, oddTabP15N10, oddTabP15N11,
    oddTabP15N12, oddTabP15N13, oddTabP15N14, oddTabP15N15,
    oddTabP15N16, oddTabP15N17, oddTabP15N18, oddTabP15N19,
    oddTabP15N20, oddTabP15N21, oddTabP15N22, oddTabP15N23,
    oddTabP15N24, oddTabP15N25, oddTabP15N26, oddTabP15N27,
    oddTabP15N28, oddTabP15N29, oddTabP15N30, oddTabP15N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
