/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P14G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P14G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P14G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P14G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P14G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P14G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P14G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P14G3

/-!
# The odd table kernel on panel `14`

The flags of the `32` nodes of panel `14` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `14`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP14 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 14 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP14N0, oddTabFlagP14N1, oddTabFlagP14N2, oddTabFlagP14N3,
    oddTabFlagP14N4, oddTabFlagP14N5, oddTabFlagP14N6, oddTabFlagP14N7,
    oddTabFlagP14N8, oddTabFlagP14N9, oddTabFlagP14N10, oddTabFlagP14N11,
    oddTabFlagP14N12, oddTabFlagP14N13, oddTabFlagP14N14, oddTabFlagP14N15,
    oddTabFlagP14N16, oddTabFlagP14N17, oddTabFlagP14N18, oddTabFlagP14N19,
    oddTabFlagP14N20, oddTabFlagP14N21, oddTabFlagP14N22, oddTabFlagP14N23,
    oddTabFlagP14N24, oddTabFlagP14N25, oddTabFlagP14N26, oddTabFlagP14N27,
    oddTabFlagP14N28, oddTabFlagP14N29, oddTabFlagP14N30, oddTabFlagP14N31]

/-- The pair rows of the `32` nodes of panel `14` with the node weights, plus the bias. -/
def oddTabPanelLitP14 : ℕ := precomputed% 20800 0x70cd3d3a5125ecd1
  computed_nat% (Int.toNat (
      (gramNodeWeight 14 0 : ℤ) * pairsWide 650 oddTabLitP14N0 +
      (gramNodeWeight 14 1 : ℤ) * pairsWide 650 oddTabLitP14N1 +
      (gramNodeWeight 14 2 : ℤ) * pairsWide 650 oddTabLitP14N2 +
      (gramNodeWeight 14 3 : ℤ) * pairsWide 650 oddTabLitP14N3 +
      (gramNodeWeight 14 4 : ℤ) * pairsWide 650 oddTabLitP14N4 +
      (gramNodeWeight 14 5 : ℤ) * pairsWide 650 oddTabLitP14N5 +
      (gramNodeWeight 14 6 : ℤ) * pairsWide 650 oddTabLitP14N6 +
      (gramNodeWeight 14 7 : ℤ) * pairsWide 650 oddTabLitP14N7 +
      (gramNodeWeight 14 8 : ℤ) * pairsWide 650 oddTabLitP14N8 +
      (gramNodeWeight 14 9 : ℤ) * pairsWide 650 oddTabLitP14N9 +
      (gramNodeWeight 14 10 : ℤ) * pairsWide 650 oddTabLitP14N10 +
      (gramNodeWeight 14 11 : ℤ) * pairsWide 650 oddTabLitP14N11 +
      (gramNodeWeight 14 12 : ℤ) * pairsWide 650 oddTabLitP14N12 +
      (gramNodeWeight 14 13 : ℤ) * pairsWide 650 oddTabLitP14N13 +
      (gramNodeWeight 14 14 : ℤ) * pairsWide 650 oddTabLitP14N14 +
      (gramNodeWeight 14 15 : ℤ) * pairsWide 650 oddTabLitP14N15 +
      (gramNodeWeight 14 16 : ℤ) * pairsWide 650 oddTabLitP14N16 +
      (gramNodeWeight 14 17 : ℤ) * pairsWide 650 oddTabLitP14N17 +
      (gramNodeWeight 14 18 : ℤ) * pairsWide 650 oddTabLitP14N18 +
      (gramNodeWeight 14 19 : ℤ) * pairsWide 650 oddTabLitP14N19 +
      (gramNodeWeight 14 20 : ℤ) * pairsWide 650 oddTabLitP14N20 +
      (gramNodeWeight 14 21 : ℤ) * pairsWide 650 oddTabLitP14N21 +
      (gramNodeWeight 14 22 : ℤ) * pairsWide 650 oddTabLitP14N22 +
      (gramNodeWeight 14 23 : ℤ) * pairsWide 650 oddTabLitP14N23 +
      (gramNodeWeight 14 24 : ℤ) * pairsWide 650 oddTabLitP14N24 +
      (gramNodeWeight 14 25 : ℤ) * pairsWide 650 oddTabLitP14N25 +
      (gramNodeWeight 14 26 : ℤ) * pairsWide 650 oddTabLitP14N26 +
      (gramNodeWeight 14 27 : ℤ) * pairsWide 650 oddTabLitP14N27 +
      (gramNodeWeight 14 28 : ℤ) * pairsWide 650 oddTabLitP14N28 +
      (gramNodeWeight 14 29 : ℤ) * pairsWide 650 oddTabLitP14N29 +
      (gramNodeWeight 14 30 : ℤ) * pairsWide 650 oddTabLitP14N30 +
      (gramNodeWeight 14 31 : ℤ) * pairsWide 650 oddTabLitP14N31 +
      zBias 256 650))

/-- The panel `14` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP14 : (oddTabPanelLitP14 : ℤ) = oddTabPanelSum 14 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP14N0, oddTabP14N1, oddTabP14N2, oddTabP14N3,
    oddTabP14N4, oddTabP14N5, oddTabP14N6, oddTabP14N7,
    oddTabP14N8, oddTabP14N9, oddTabP14N10, oddTabP14N11,
    oddTabP14N12, oddTabP14N13, oddTabP14N14, oddTabP14N15,
    oddTabP14N16, oddTabP14N17, oddTabP14N18, oddTabP14N19,
    oddTabP14N20, oddTabP14N21, oddTabP14N22, oddTabP14N23,
    oddTabP14N24, oddTabP14N25, oddTabP14N26, oddTabP14N27,
    oddTabP14N28, oddTabP14N29, oddTabP14N30, oddTabP14N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
