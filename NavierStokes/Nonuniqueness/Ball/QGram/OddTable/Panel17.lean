/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P17G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P17G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P17G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P17G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P17G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P17G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P17G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P17G3

/-!
# The odd table kernel on panel `17`

The flags of the `32` nodes of panel `17` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `17`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP17 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 17 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP17N0, oddTabFlagP17N1, oddTabFlagP17N2, oddTabFlagP17N3,
    oddTabFlagP17N4, oddTabFlagP17N5, oddTabFlagP17N6, oddTabFlagP17N7,
    oddTabFlagP17N8, oddTabFlagP17N9, oddTabFlagP17N10, oddTabFlagP17N11,
    oddTabFlagP17N12, oddTabFlagP17N13, oddTabFlagP17N14, oddTabFlagP17N15,
    oddTabFlagP17N16, oddTabFlagP17N17, oddTabFlagP17N18, oddTabFlagP17N19,
    oddTabFlagP17N20, oddTabFlagP17N21, oddTabFlagP17N22, oddTabFlagP17N23,
    oddTabFlagP17N24, oddTabFlagP17N25, oddTabFlagP17N26, oddTabFlagP17N27,
    oddTabFlagP17N28, oddTabFlagP17N29, oddTabFlagP17N30, oddTabFlagP17N31]

/-- The pair rows of the `32` nodes of panel `17` with the node weights, plus the bias. -/
def oddTabPanelLitP17 : ℕ := precomputed% 20800 0x312ce3eb23a4be5a
  computed_nat% (Int.toNat (
      (gramNodeWeight 17 0 : ℤ) * pairsWide 650 oddTabLitP17N0 +
      (gramNodeWeight 17 1 : ℤ) * pairsWide 650 oddTabLitP17N1 +
      (gramNodeWeight 17 2 : ℤ) * pairsWide 650 oddTabLitP17N2 +
      (gramNodeWeight 17 3 : ℤ) * pairsWide 650 oddTabLitP17N3 +
      (gramNodeWeight 17 4 : ℤ) * pairsWide 650 oddTabLitP17N4 +
      (gramNodeWeight 17 5 : ℤ) * pairsWide 650 oddTabLitP17N5 +
      (gramNodeWeight 17 6 : ℤ) * pairsWide 650 oddTabLitP17N6 +
      (gramNodeWeight 17 7 : ℤ) * pairsWide 650 oddTabLitP17N7 +
      (gramNodeWeight 17 8 : ℤ) * pairsWide 650 oddTabLitP17N8 +
      (gramNodeWeight 17 9 : ℤ) * pairsWide 650 oddTabLitP17N9 +
      (gramNodeWeight 17 10 : ℤ) * pairsWide 650 oddTabLitP17N10 +
      (gramNodeWeight 17 11 : ℤ) * pairsWide 650 oddTabLitP17N11 +
      (gramNodeWeight 17 12 : ℤ) * pairsWide 650 oddTabLitP17N12 +
      (gramNodeWeight 17 13 : ℤ) * pairsWide 650 oddTabLitP17N13 +
      (gramNodeWeight 17 14 : ℤ) * pairsWide 650 oddTabLitP17N14 +
      (gramNodeWeight 17 15 : ℤ) * pairsWide 650 oddTabLitP17N15 +
      (gramNodeWeight 17 16 : ℤ) * pairsWide 650 oddTabLitP17N16 +
      (gramNodeWeight 17 17 : ℤ) * pairsWide 650 oddTabLitP17N17 +
      (gramNodeWeight 17 18 : ℤ) * pairsWide 650 oddTabLitP17N18 +
      (gramNodeWeight 17 19 : ℤ) * pairsWide 650 oddTabLitP17N19 +
      (gramNodeWeight 17 20 : ℤ) * pairsWide 650 oddTabLitP17N20 +
      (gramNodeWeight 17 21 : ℤ) * pairsWide 650 oddTabLitP17N21 +
      (gramNodeWeight 17 22 : ℤ) * pairsWide 650 oddTabLitP17N22 +
      (gramNodeWeight 17 23 : ℤ) * pairsWide 650 oddTabLitP17N23 +
      (gramNodeWeight 17 24 : ℤ) * pairsWide 650 oddTabLitP17N24 +
      (gramNodeWeight 17 25 : ℤ) * pairsWide 650 oddTabLitP17N25 +
      (gramNodeWeight 17 26 : ℤ) * pairsWide 650 oddTabLitP17N26 +
      (gramNodeWeight 17 27 : ℤ) * pairsWide 650 oddTabLitP17N27 +
      (gramNodeWeight 17 28 : ℤ) * pairsWide 650 oddTabLitP17N28 +
      (gramNodeWeight 17 29 : ℤ) * pairsWide 650 oddTabLitP17N29 +
      (gramNodeWeight 17 30 : ℤ) * pairsWide 650 oddTabLitP17N30 +
      (gramNodeWeight 17 31 : ℤ) * pairsWide 650 oddTabLitP17N31 +
      zBias 256 650))

/-- The panel `17` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP17 : (oddTabPanelLitP17 : ℤ) = oddTabPanelSum 17 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP17N0, oddTabP17N1, oddTabP17N2, oddTabP17N3,
    oddTabP17N4, oddTabP17N5, oddTabP17N6, oddTabP17N7,
    oddTabP17N8, oddTabP17N9, oddTabP17N10, oddTabP17N11,
    oddTabP17N12, oddTabP17N13, oddTabP17N14, oddTabP17N15,
    oddTabP17N16, oddTabP17N17, oddTabP17N18, oddTabP17N19,
    oddTabP17N20, oddTabP17N21, oddTabP17N22, oddTabP17N23,
    oddTabP17N24, oddTabP17N25, oddTabP17N26, oddTabP17N27,
    oddTabP17N28, oddTabP17N29, oddTabP17N30, oddTabP17N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
