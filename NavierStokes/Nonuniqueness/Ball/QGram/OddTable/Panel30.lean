/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P30G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P30G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P30G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P30G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P30G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P30G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P30G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P30G3

/-!
# The odd table kernel on panel `30`

The flags of the `32` nodes of panel `30` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `30`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP30 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 30 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP30N0, oddTabFlagP30N1, oddTabFlagP30N2, oddTabFlagP30N3,
    oddTabFlagP30N4, oddTabFlagP30N5, oddTabFlagP30N6, oddTabFlagP30N7,
    oddTabFlagP30N8, oddTabFlagP30N9, oddTabFlagP30N10, oddTabFlagP30N11,
    oddTabFlagP30N12, oddTabFlagP30N13, oddTabFlagP30N14, oddTabFlagP30N15,
    oddTabFlagP30N16, oddTabFlagP30N17, oddTabFlagP30N18, oddTabFlagP30N19,
    oddTabFlagP30N20, oddTabFlagP30N21, oddTabFlagP30N22, oddTabFlagP30N23,
    oddTabFlagP30N24, oddTabFlagP30N25, oddTabFlagP30N26, oddTabFlagP30N27,
    oddTabFlagP30N28, oddTabFlagP30N29, oddTabFlagP30N30, oddTabFlagP30N31]

/-- The pair rows of the `32` nodes of panel `30` with the node weights, plus the bias. -/
def oddTabPanelLitP30 : ℕ := precomputed% 20800 0xa23a6b168d227af4
  computed_nat% (Int.toNat (
      (gramNodeWeight 30 0 : ℤ) * pairsWide 650 oddTabLitP30N0 +
      (gramNodeWeight 30 1 : ℤ) * pairsWide 650 oddTabLitP30N1 +
      (gramNodeWeight 30 2 : ℤ) * pairsWide 650 oddTabLitP30N2 +
      (gramNodeWeight 30 3 : ℤ) * pairsWide 650 oddTabLitP30N3 +
      (gramNodeWeight 30 4 : ℤ) * pairsWide 650 oddTabLitP30N4 +
      (gramNodeWeight 30 5 : ℤ) * pairsWide 650 oddTabLitP30N5 +
      (gramNodeWeight 30 6 : ℤ) * pairsWide 650 oddTabLitP30N6 +
      (gramNodeWeight 30 7 : ℤ) * pairsWide 650 oddTabLitP30N7 +
      (gramNodeWeight 30 8 : ℤ) * pairsWide 650 oddTabLitP30N8 +
      (gramNodeWeight 30 9 : ℤ) * pairsWide 650 oddTabLitP30N9 +
      (gramNodeWeight 30 10 : ℤ) * pairsWide 650 oddTabLitP30N10 +
      (gramNodeWeight 30 11 : ℤ) * pairsWide 650 oddTabLitP30N11 +
      (gramNodeWeight 30 12 : ℤ) * pairsWide 650 oddTabLitP30N12 +
      (gramNodeWeight 30 13 : ℤ) * pairsWide 650 oddTabLitP30N13 +
      (gramNodeWeight 30 14 : ℤ) * pairsWide 650 oddTabLitP30N14 +
      (gramNodeWeight 30 15 : ℤ) * pairsWide 650 oddTabLitP30N15 +
      (gramNodeWeight 30 16 : ℤ) * pairsWide 650 oddTabLitP30N16 +
      (gramNodeWeight 30 17 : ℤ) * pairsWide 650 oddTabLitP30N17 +
      (gramNodeWeight 30 18 : ℤ) * pairsWide 650 oddTabLitP30N18 +
      (gramNodeWeight 30 19 : ℤ) * pairsWide 650 oddTabLitP30N19 +
      (gramNodeWeight 30 20 : ℤ) * pairsWide 650 oddTabLitP30N20 +
      (gramNodeWeight 30 21 : ℤ) * pairsWide 650 oddTabLitP30N21 +
      (gramNodeWeight 30 22 : ℤ) * pairsWide 650 oddTabLitP30N22 +
      (gramNodeWeight 30 23 : ℤ) * pairsWide 650 oddTabLitP30N23 +
      (gramNodeWeight 30 24 : ℤ) * pairsWide 650 oddTabLitP30N24 +
      (gramNodeWeight 30 25 : ℤ) * pairsWide 650 oddTabLitP30N25 +
      (gramNodeWeight 30 26 : ℤ) * pairsWide 650 oddTabLitP30N26 +
      (gramNodeWeight 30 27 : ℤ) * pairsWide 650 oddTabLitP30N27 +
      (gramNodeWeight 30 28 : ℤ) * pairsWide 650 oddTabLitP30N28 +
      (gramNodeWeight 30 29 : ℤ) * pairsWide 650 oddTabLitP30N29 +
      (gramNodeWeight 30 30 : ℤ) * pairsWide 650 oddTabLitP30N30 +
      (gramNodeWeight 30 31 : ℤ) * pairsWide 650 oddTabLitP30N31 +
      zBias 256 650))

/-- The panel `30` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP30 : (oddTabPanelLitP30 : ℤ) = oddTabPanelSum 30 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP30N0, oddTabP30N1, oddTabP30N2, oddTabP30N3,
    oddTabP30N4, oddTabP30N5, oddTabP30N6, oddTabP30N7,
    oddTabP30N8, oddTabP30N9, oddTabP30N10, oddTabP30N11,
    oddTabP30N12, oddTabP30N13, oddTabP30N14, oddTabP30N15,
    oddTabP30N16, oddTabP30N17, oddTabP30N18, oddTabP30N19,
    oddTabP30N20, oddTabP30N21, oddTabP30N22, oddTabP30N23,
    oddTabP30N24, oddTabP30N25, oddTabP30N26, oddTabP30N27,
    oddTabP30N28, oddTabP30N29, oddTabP30N30, oddTabP30N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
