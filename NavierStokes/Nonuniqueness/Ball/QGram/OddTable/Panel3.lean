/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P3G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P3G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P3G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P3G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P3G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P3G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P3G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P3G3

/-!
# The odd table kernel on panel `3`

The flags of the `32` nodes of panel `3` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `3`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP3 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 3 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP3N0, oddTabFlagP3N1, oddTabFlagP3N2, oddTabFlagP3N3,
    oddTabFlagP3N4, oddTabFlagP3N5, oddTabFlagP3N6, oddTabFlagP3N7,
    oddTabFlagP3N8, oddTabFlagP3N9, oddTabFlagP3N10, oddTabFlagP3N11,
    oddTabFlagP3N12, oddTabFlagP3N13, oddTabFlagP3N14, oddTabFlagP3N15,
    oddTabFlagP3N16, oddTabFlagP3N17, oddTabFlagP3N18, oddTabFlagP3N19,
    oddTabFlagP3N20, oddTabFlagP3N21, oddTabFlagP3N22, oddTabFlagP3N23,
    oddTabFlagP3N24, oddTabFlagP3N25, oddTabFlagP3N26, oddTabFlagP3N27,
    oddTabFlagP3N28, oddTabFlagP3N29, oddTabFlagP3N30, oddTabFlagP3N31]

/-- The pair rows of the `32` nodes of panel `3` with the node weights, plus the bias. -/
def oddTabPanelLitP3 : ℕ := precomputed% 20800 0x7238b5bcd51dc7f7
  computed_nat% (Int.toNat (
      (gramNodeWeight 3 0 : ℤ) * pairsWide 650 oddTabLitP3N0 +
      (gramNodeWeight 3 1 : ℤ) * pairsWide 650 oddTabLitP3N1 +
      (gramNodeWeight 3 2 : ℤ) * pairsWide 650 oddTabLitP3N2 +
      (gramNodeWeight 3 3 : ℤ) * pairsWide 650 oddTabLitP3N3 +
      (gramNodeWeight 3 4 : ℤ) * pairsWide 650 oddTabLitP3N4 +
      (gramNodeWeight 3 5 : ℤ) * pairsWide 650 oddTabLitP3N5 +
      (gramNodeWeight 3 6 : ℤ) * pairsWide 650 oddTabLitP3N6 +
      (gramNodeWeight 3 7 : ℤ) * pairsWide 650 oddTabLitP3N7 +
      (gramNodeWeight 3 8 : ℤ) * pairsWide 650 oddTabLitP3N8 +
      (gramNodeWeight 3 9 : ℤ) * pairsWide 650 oddTabLitP3N9 +
      (gramNodeWeight 3 10 : ℤ) * pairsWide 650 oddTabLitP3N10 +
      (gramNodeWeight 3 11 : ℤ) * pairsWide 650 oddTabLitP3N11 +
      (gramNodeWeight 3 12 : ℤ) * pairsWide 650 oddTabLitP3N12 +
      (gramNodeWeight 3 13 : ℤ) * pairsWide 650 oddTabLitP3N13 +
      (gramNodeWeight 3 14 : ℤ) * pairsWide 650 oddTabLitP3N14 +
      (gramNodeWeight 3 15 : ℤ) * pairsWide 650 oddTabLitP3N15 +
      (gramNodeWeight 3 16 : ℤ) * pairsWide 650 oddTabLitP3N16 +
      (gramNodeWeight 3 17 : ℤ) * pairsWide 650 oddTabLitP3N17 +
      (gramNodeWeight 3 18 : ℤ) * pairsWide 650 oddTabLitP3N18 +
      (gramNodeWeight 3 19 : ℤ) * pairsWide 650 oddTabLitP3N19 +
      (gramNodeWeight 3 20 : ℤ) * pairsWide 650 oddTabLitP3N20 +
      (gramNodeWeight 3 21 : ℤ) * pairsWide 650 oddTabLitP3N21 +
      (gramNodeWeight 3 22 : ℤ) * pairsWide 650 oddTabLitP3N22 +
      (gramNodeWeight 3 23 : ℤ) * pairsWide 650 oddTabLitP3N23 +
      (gramNodeWeight 3 24 : ℤ) * pairsWide 650 oddTabLitP3N24 +
      (gramNodeWeight 3 25 : ℤ) * pairsWide 650 oddTabLitP3N25 +
      (gramNodeWeight 3 26 : ℤ) * pairsWide 650 oddTabLitP3N26 +
      (gramNodeWeight 3 27 : ℤ) * pairsWide 650 oddTabLitP3N27 +
      (gramNodeWeight 3 28 : ℤ) * pairsWide 650 oddTabLitP3N28 +
      (gramNodeWeight 3 29 : ℤ) * pairsWide 650 oddTabLitP3N29 +
      (gramNodeWeight 3 30 : ℤ) * pairsWide 650 oddTabLitP3N30 +
      (gramNodeWeight 3 31 : ℤ) * pairsWide 650 oddTabLitP3N31 +
      zBias 256 650))

/-- The panel `3` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP3 : (oddTabPanelLitP3 : ℤ) = oddTabPanelSum 3 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP3N0, oddTabP3N1, oddTabP3N2, oddTabP3N3,
    oddTabP3N4, oddTabP3N5, oddTabP3N6, oddTabP3N7,
    oddTabP3N8, oddTabP3N9, oddTabP3N10, oddTabP3N11,
    oddTabP3N12, oddTabP3N13, oddTabP3N14, oddTabP3N15,
    oddTabP3N16, oddTabP3N17, oddTabP3N18, oddTabP3N19,
    oddTabP3N20, oddTabP3N21, oddTabP3N22, oddTabP3N23,
    oddTabP3N24, oddTabP3N25, oddTabP3N26, oddTabP3N27,
    oddTabP3N28, oddTabP3N29, oddTabP3N30, oddTabP3N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
