/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P24G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P24G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P24G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P24G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P24G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P24G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P24G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P24G3

/-!
# The odd table kernel on panel `24`

The flags of the `32` nodes of panel `24` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `24`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP24 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 24 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP24N0, oddTabFlagP24N1, oddTabFlagP24N2, oddTabFlagP24N3,
    oddTabFlagP24N4, oddTabFlagP24N5, oddTabFlagP24N6, oddTabFlagP24N7,
    oddTabFlagP24N8, oddTabFlagP24N9, oddTabFlagP24N10, oddTabFlagP24N11,
    oddTabFlagP24N12, oddTabFlagP24N13, oddTabFlagP24N14, oddTabFlagP24N15,
    oddTabFlagP24N16, oddTabFlagP24N17, oddTabFlagP24N18, oddTabFlagP24N19,
    oddTabFlagP24N20, oddTabFlagP24N21, oddTabFlagP24N22, oddTabFlagP24N23,
    oddTabFlagP24N24, oddTabFlagP24N25, oddTabFlagP24N26, oddTabFlagP24N27,
    oddTabFlagP24N28, oddTabFlagP24N29, oddTabFlagP24N30, oddTabFlagP24N31]

/-- The pair rows of the `32` nodes of panel `24` with the node weights, plus the bias. -/
def oddTabPanelLitP24 : ℕ := precomputed% 20800 0x84ef4c461276f639
  computed_nat% (Int.toNat (
      (gramNodeWeight 24 0 : ℤ) * pairsWide 650 oddTabLitP24N0 +
      (gramNodeWeight 24 1 : ℤ) * pairsWide 650 oddTabLitP24N1 +
      (gramNodeWeight 24 2 : ℤ) * pairsWide 650 oddTabLitP24N2 +
      (gramNodeWeight 24 3 : ℤ) * pairsWide 650 oddTabLitP24N3 +
      (gramNodeWeight 24 4 : ℤ) * pairsWide 650 oddTabLitP24N4 +
      (gramNodeWeight 24 5 : ℤ) * pairsWide 650 oddTabLitP24N5 +
      (gramNodeWeight 24 6 : ℤ) * pairsWide 650 oddTabLitP24N6 +
      (gramNodeWeight 24 7 : ℤ) * pairsWide 650 oddTabLitP24N7 +
      (gramNodeWeight 24 8 : ℤ) * pairsWide 650 oddTabLitP24N8 +
      (gramNodeWeight 24 9 : ℤ) * pairsWide 650 oddTabLitP24N9 +
      (gramNodeWeight 24 10 : ℤ) * pairsWide 650 oddTabLitP24N10 +
      (gramNodeWeight 24 11 : ℤ) * pairsWide 650 oddTabLitP24N11 +
      (gramNodeWeight 24 12 : ℤ) * pairsWide 650 oddTabLitP24N12 +
      (gramNodeWeight 24 13 : ℤ) * pairsWide 650 oddTabLitP24N13 +
      (gramNodeWeight 24 14 : ℤ) * pairsWide 650 oddTabLitP24N14 +
      (gramNodeWeight 24 15 : ℤ) * pairsWide 650 oddTabLitP24N15 +
      (gramNodeWeight 24 16 : ℤ) * pairsWide 650 oddTabLitP24N16 +
      (gramNodeWeight 24 17 : ℤ) * pairsWide 650 oddTabLitP24N17 +
      (gramNodeWeight 24 18 : ℤ) * pairsWide 650 oddTabLitP24N18 +
      (gramNodeWeight 24 19 : ℤ) * pairsWide 650 oddTabLitP24N19 +
      (gramNodeWeight 24 20 : ℤ) * pairsWide 650 oddTabLitP24N20 +
      (gramNodeWeight 24 21 : ℤ) * pairsWide 650 oddTabLitP24N21 +
      (gramNodeWeight 24 22 : ℤ) * pairsWide 650 oddTabLitP24N22 +
      (gramNodeWeight 24 23 : ℤ) * pairsWide 650 oddTabLitP24N23 +
      (gramNodeWeight 24 24 : ℤ) * pairsWide 650 oddTabLitP24N24 +
      (gramNodeWeight 24 25 : ℤ) * pairsWide 650 oddTabLitP24N25 +
      (gramNodeWeight 24 26 : ℤ) * pairsWide 650 oddTabLitP24N26 +
      (gramNodeWeight 24 27 : ℤ) * pairsWide 650 oddTabLitP24N27 +
      (gramNodeWeight 24 28 : ℤ) * pairsWide 650 oddTabLitP24N28 +
      (gramNodeWeight 24 29 : ℤ) * pairsWide 650 oddTabLitP24N29 +
      (gramNodeWeight 24 30 : ℤ) * pairsWide 650 oddTabLitP24N30 +
      (gramNodeWeight 24 31 : ℤ) * pairsWide 650 oddTabLitP24N31 +
      zBias 256 650))

/-- The panel `24` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP24 : (oddTabPanelLitP24 : ℤ) = oddTabPanelSum 24 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP24N0, oddTabP24N1, oddTabP24N2, oddTabP24N3,
    oddTabP24N4, oddTabP24N5, oddTabP24N6, oddTabP24N7,
    oddTabP24N8, oddTabP24N9, oddTabP24N10, oddTabP24N11,
    oddTabP24N12, oddTabP24N13, oddTabP24N14, oddTabP24N15,
    oddTabP24N16, oddTabP24N17, oddTabP24N18, oddTabP24N19,
    oddTabP24N20, oddTabP24N21, oddTabP24N22, oddTabP24N23,
    oddTabP24N24, oddTabP24N25, oddTabP24N26, oddTabP24N27,
    oddTabP24N28, oddTabP24N29, oddTabP24N30, oddTabP24N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
