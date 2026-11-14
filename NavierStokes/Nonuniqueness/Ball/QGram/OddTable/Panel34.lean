/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P34G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P34G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P34G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P34G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P34G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P34G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P34G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P34G3

/-!
# The odd table kernel on panel `34`

The flags of the `32` nodes of panel `34` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `34`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP34 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 34 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP34N0, oddTabFlagP34N1, oddTabFlagP34N2, oddTabFlagP34N3,
    oddTabFlagP34N4, oddTabFlagP34N5, oddTabFlagP34N6, oddTabFlagP34N7,
    oddTabFlagP34N8, oddTabFlagP34N9, oddTabFlagP34N10, oddTabFlagP34N11,
    oddTabFlagP34N12, oddTabFlagP34N13, oddTabFlagP34N14, oddTabFlagP34N15,
    oddTabFlagP34N16, oddTabFlagP34N17, oddTabFlagP34N18, oddTabFlagP34N19,
    oddTabFlagP34N20, oddTabFlagP34N21, oddTabFlagP34N22, oddTabFlagP34N23,
    oddTabFlagP34N24, oddTabFlagP34N25, oddTabFlagP34N26, oddTabFlagP34N27,
    oddTabFlagP34N28, oddTabFlagP34N29, oddTabFlagP34N30, oddTabFlagP34N31]

/-- The pair rows of the `32` nodes of panel `34` with the node weights, plus the bias. -/
def oddTabPanelLitP34 : ℕ := precomputed% 20800 0xc31538c689f59ee1
  computed_nat% (Int.toNat (
      (gramNodeWeight 34 0 : ℤ) * pairsWide 650 oddTabLitP34N0 +
      (gramNodeWeight 34 1 : ℤ) * pairsWide 650 oddTabLitP34N1 +
      (gramNodeWeight 34 2 : ℤ) * pairsWide 650 oddTabLitP34N2 +
      (gramNodeWeight 34 3 : ℤ) * pairsWide 650 oddTabLitP34N3 +
      (gramNodeWeight 34 4 : ℤ) * pairsWide 650 oddTabLitP34N4 +
      (gramNodeWeight 34 5 : ℤ) * pairsWide 650 oddTabLitP34N5 +
      (gramNodeWeight 34 6 : ℤ) * pairsWide 650 oddTabLitP34N6 +
      (gramNodeWeight 34 7 : ℤ) * pairsWide 650 oddTabLitP34N7 +
      (gramNodeWeight 34 8 : ℤ) * pairsWide 650 oddTabLitP34N8 +
      (gramNodeWeight 34 9 : ℤ) * pairsWide 650 oddTabLitP34N9 +
      (gramNodeWeight 34 10 : ℤ) * pairsWide 650 oddTabLitP34N10 +
      (gramNodeWeight 34 11 : ℤ) * pairsWide 650 oddTabLitP34N11 +
      (gramNodeWeight 34 12 : ℤ) * pairsWide 650 oddTabLitP34N12 +
      (gramNodeWeight 34 13 : ℤ) * pairsWide 650 oddTabLitP34N13 +
      (gramNodeWeight 34 14 : ℤ) * pairsWide 650 oddTabLitP34N14 +
      (gramNodeWeight 34 15 : ℤ) * pairsWide 650 oddTabLitP34N15 +
      (gramNodeWeight 34 16 : ℤ) * pairsWide 650 oddTabLitP34N16 +
      (gramNodeWeight 34 17 : ℤ) * pairsWide 650 oddTabLitP34N17 +
      (gramNodeWeight 34 18 : ℤ) * pairsWide 650 oddTabLitP34N18 +
      (gramNodeWeight 34 19 : ℤ) * pairsWide 650 oddTabLitP34N19 +
      (gramNodeWeight 34 20 : ℤ) * pairsWide 650 oddTabLitP34N20 +
      (gramNodeWeight 34 21 : ℤ) * pairsWide 650 oddTabLitP34N21 +
      (gramNodeWeight 34 22 : ℤ) * pairsWide 650 oddTabLitP34N22 +
      (gramNodeWeight 34 23 : ℤ) * pairsWide 650 oddTabLitP34N23 +
      (gramNodeWeight 34 24 : ℤ) * pairsWide 650 oddTabLitP34N24 +
      (gramNodeWeight 34 25 : ℤ) * pairsWide 650 oddTabLitP34N25 +
      (gramNodeWeight 34 26 : ℤ) * pairsWide 650 oddTabLitP34N26 +
      (gramNodeWeight 34 27 : ℤ) * pairsWide 650 oddTabLitP34N27 +
      (gramNodeWeight 34 28 : ℤ) * pairsWide 650 oddTabLitP34N28 +
      (gramNodeWeight 34 29 : ℤ) * pairsWide 650 oddTabLitP34N29 +
      (gramNodeWeight 34 30 : ℤ) * pairsWide 650 oddTabLitP34N30 +
      (gramNodeWeight 34 31 : ℤ) * pairsWide 650 oddTabLitP34N31 +
      zBias 256 650))

/-- The panel `34` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP34 : (oddTabPanelLitP34 : ℤ) = oddTabPanelSum 34 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP34N0, oddTabP34N1, oddTabP34N2, oddTabP34N3,
    oddTabP34N4, oddTabP34N5, oddTabP34N6, oddTabP34N7,
    oddTabP34N8, oddTabP34N9, oddTabP34N10, oddTabP34N11,
    oddTabP34N12, oddTabP34N13, oddTabP34N14, oddTabP34N15,
    oddTabP34N16, oddTabP34N17, oddTabP34N18, oddTabP34N19,
    oddTabP34N20, oddTabP34N21, oddTabP34N22, oddTabP34N23,
    oddTabP34N24, oddTabP34N25, oddTabP34N26, oddTabP34N27,
    oddTabP34N28, oddTabP34N29, oddTabP34N30, oddTabP34N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
