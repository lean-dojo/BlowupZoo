/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P25G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P25G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P25G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P25G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P25G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P25G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P25G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P25G3

/-!
# The odd table kernel on panel `25`

The flags of the `32` nodes of panel `25` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `25`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP25 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 25 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP25N0, oddTabFlagP25N1, oddTabFlagP25N2, oddTabFlagP25N3,
    oddTabFlagP25N4, oddTabFlagP25N5, oddTabFlagP25N6, oddTabFlagP25N7,
    oddTabFlagP25N8, oddTabFlagP25N9, oddTabFlagP25N10, oddTabFlagP25N11,
    oddTabFlagP25N12, oddTabFlagP25N13, oddTabFlagP25N14, oddTabFlagP25N15,
    oddTabFlagP25N16, oddTabFlagP25N17, oddTabFlagP25N18, oddTabFlagP25N19,
    oddTabFlagP25N20, oddTabFlagP25N21, oddTabFlagP25N22, oddTabFlagP25N23,
    oddTabFlagP25N24, oddTabFlagP25N25, oddTabFlagP25N26, oddTabFlagP25N27,
    oddTabFlagP25N28, oddTabFlagP25N29, oddTabFlagP25N30, oddTabFlagP25N31]

/-- The pair rows of the `32` nodes of panel `25` with the node weights, plus the bias. -/
def oddTabPanelLitP25 : ℕ := precomputed% 20800 0xeb9cbbf5738493f2
  computed_nat% (Int.toNat (
      (gramNodeWeight 25 0 : ℤ) * pairsWide 650 oddTabLitP25N0 +
      (gramNodeWeight 25 1 : ℤ) * pairsWide 650 oddTabLitP25N1 +
      (gramNodeWeight 25 2 : ℤ) * pairsWide 650 oddTabLitP25N2 +
      (gramNodeWeight 25 3 : ℤ) * pairsWide 650 oddTabLitP25N3 +
      (gramNodeWeight 25 4 : ℤ) * pairsWide 650 oddTabLitP25N4 +
      (gramNodeWeight 25 5 : ℤ) * pairsWide 650 oddTabLitP25N5 +
      (gramNodeWeight 25 6 : ℤ) * pairsWide 650 oddTabLitP25N6 +
      (gramNodeWeight 25 7 : ℤ) * pairsWide 650 oddTabLitP25N7 +
      (gramNodeWeight 25 8 : ℤ) * pairsWide 650 oddTabLitP25N8 +
      (gramNodeWeight 25 9 : ℤ) * pairsWide 650 oddTabLitP25N9 +
      (gramNodeWeight 25 10 : ℤ) * pairsWide 650 oddTabLitP25N10 +
      (gramNodeWeight 25 11 : ℤ) * pairsWide 650 oddTabLitP25N11 +
      (gramNodeWeight 25 12 : ℤ) * pairsWide 650 oddTabLitP25N12 +
      (gramNodeWeight 25 13 : ℤ) * pairsWide 650 oddTabLitP25N13 +
      (gramNodeWeight 25 14 : ℤ) * pairsWide 650 oddTabLitP25N14 +
      (gramNodeWeight 25 15 : ℤ) * pairsWide 650 oddTabLitP25N15 +
      (gramNodeWeight 25 16 : ℤ) * pairsWide 650 oddTabLitP25N16 +
      (gramNodeWeight 25 17 : ℤ) * pairsWide 650 oddTabLitP25N17 +
      (gramNodeWeight 25 18 : ℤ) * pairsWide 650 oddTabLitP25N18 +
      (gramNodeWeight 25 19 : ℤ) * pairsWide 650 oddTabLitP25N19 +
      (gramNodeWeight 25 20 : ℤ) * pairsWide 650 oddTabLitP25N20 +
      (gramNodeWeight 25 21 : ℤ) * pairsWide 650 oddTabLitP25N21 +
      (gramNodeWeight 25 22 : ℤ) * pairsWide 650 oddTabLitP25N22 +
      (gramNodeWeight 25 23 : ℤ) * pairsWide 650 oddTabLitP25N23 +
      (gramNodeWeight 25 24 : ℤ) * pairsWide 650 oddTabLitP25N24 +
      (gramNodeWeight 25 25 : ℤ) * pairsWide 650 oddTabLitP25N25 +
      (gramNodeWeight 25 26 : ℤ) * pairsWide 650 oddTabLitP25N26 +
      (gramNodeWeight 25 27 : ℤ) * pairsWide 650 oddTabLitP25N27 +
      (gramNodeWeight 25 28 : ℤ) * pairsWide 650 oddTabLitP25N28 +
      (gramNodeWeight 25 29 : ℤ) * pairsWide 650 oddTabLitP25N29 +
      (gramNodeWeight 25 30 : ℤ) * pairsWide 650 oddTabLitP25N30 +
      (gramNodeWeight 25 31 : ℤ) * pairsWide 650 oddTabLitP25N31 +
      zBias 256 650))

/-- The panel `25` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP25 : (oddTabPanelLitP25 : ℤ) = oddTabPanelSum 25 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP25N0, oddTabP25N1, oddTabP25N2, oddTabP25N3,
    oddTabP25N4, oddTabP25N5, oddTabP25N6, oddTabP25N7,
    oddTabP25N8, oddTabP25N9, oddTabP25N10, oddTabP25N11,
    oddTabP25N12, oddTabP25N13, oddTabP25N14, oddTabP25N15,
    oddTabP25N16, oddTabP25N17, oddTabP25N18, oddTabP25N19,
    oddTabP25N20, oddTabP25N21, oddTabP25N22, oddTabP25N23,
    oddTabP25N24, oddTabP25N25, oddTabP25N26, oddTabP25N27,
    oddTabP25N28, oddTabP25N29, oddTabP25N30, oddTabP25N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
