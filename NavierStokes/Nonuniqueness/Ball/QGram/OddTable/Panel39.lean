/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P39G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P39G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P39G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P39G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P39G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P39G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P39G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P39G3

/-!
# The odd table kernel on panel `39`

The flags of the `32` nodes of panel `39` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `39`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP39 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 39 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP39N0, oddTabFlagP39N1, oddTabFlagP39N2, oddTabFlagP39N3,
    oddTabFlagP39N4, oddTabFlagP39N5, oddTabFlagP39N6, oddTabFlagP39N7,
    oddTabFlagP39N8, oddTabFlagP39N9, oddTabFlagP39N10, oddTabFlagP39N11,
    oddTabFlagP39N12, oddTabFlagP39N13, oddTabFlagP39N14, oddTabFlagP39N15,
    oddTabFlagP39N16, oddTabFlagP39N17, oddTabFlagP39N18, oddTabFlagP39N19,
    oddTabFlagP39N20, oddTabFlagP39N21, oddTabFlagP39N22, oddTabFlagP39N23,
    oddTabFlagP39N24, oddTabFlagP39N25, oddTabFlagP39N26, oddTabFlagP39N27,
    oddTabFlagP39N28, oddTabFlagP39N29, oddTabFlagP39N30, oddTabFlagP39N31]

/-- The pair rows of the `32` nodes of panel `39` with the node weights, plus the bias. -/
def oddTabPanelLitP39 : ℕ := precomputed% 20800 0x98a1d448a39c52d4
  computed_nat% (Int.toNat (
      (gramNodeWeight 39 0 : ℤ) * pairsWide 650 oddTabLitP39N0 +
      (gramNodeWeight 39 1 : ℤ) * pairsWide 650 oddTabLitP39N1 +
      (gramNodeWeight 39 2 : ℤ) * pairsWide 650 oddTabLitP39N2 +
      (gramNodeWeight 39 3 : ℤ) * pairsWide 650 oddTabLitP39N3 +
      (gramNodeWeight 39 4 : ℤ) * pairsWide 650 oddTabLitP39N4 +
      (gramNodeWeight 39 5 : ℤ) * pairsWide 650 oddTabLitP39N5 +
      (gramNodeWeight 39 6 : ℤ) * pairsWide 650 oddTabLitP39N6 +
      (gramNodeWeight 39 7 : ℤ) * pairsWide 650 oddTabLitP39N7 +
      (gramNodeWeight 39 8 : ℤ) * pairsWide 650 oddTabLitP39N8 +
      (gramNodeWeight 39 9 : ℤ) * pairsWide 650 oddTabLitP39N9 +
      (gramNodeWeight 39 10 : ℤ) * pairsWide 650 oddTabLitP39N10 +
      (gramNodeWeight 39 11 : ℤ) * pairsWide 650 oddTabLitP39N11 +
      (gramNodeWeight 39 12 : ℤ) * pairsWide 650 oddTabLitP39N12 +
      (gramNodeWeight 39 13 : ℤ) * pairsWide 650 oddTabLitP39N13 +
      (gramNodeWeight 39 14 : ℤ) * pairsWide 650 oddTabLitP39N14 +
      (gramNodeWeight 39 15 : ℤ) * pairsWide 650 oddTabLitP39N15 +
      (gramNodeWeight 39 16 : ℤ) * pairsWide 650 oddTabLitP39N16 +
      (gramNodeWeight 39 17 : ℤ) * pairsWide 650 oddTabLitP39N17 +
      (gramNodeWeight 39 18 : ℤ) * pairsWide 650 oddTabLitP39N18 +
      (gramNodeWeight 39 19 : ℤ) * pairsWide 650 oddTabLitP39N19 +
      (gramNodeWeight 39 20 : ℤ) * pairsWide 650 oddTabLitP39N20 +
      (gramNodeWeight 39 21 : ℤ) * pairsWide 650 oddTabLitP39N21 +
      (gramNodeWeight 39 22 : ℤ) * pairsWide 650 oddTabLitP39N22 +
      (gramNodeWeight 39 23 : ℤ) * pairsWide 650 oddTabLitP39N23 +
      (gramNodeWeight 39 24 : ℤ) * pairsWide 650 oddTabLitP39N24 +
      (gramNodeWeight 39 25 : ℤ) * pairsWide 650 oddTabLitP39N25 +
      (gramNodeWeight 39 26 : ℤ) * pairsWide 650 oddTabLitP39N26 +
      (gramNodeWeight 39 27 : ℤ) * pairsWide 650 oddTabLitP39N27 +
      (gramNodeWeight 39 28 : ℤ) * pairsWide 650 oddTabLitP39N28 +
      (gramNodeWeight 39 29 : ℤ) * pairsWide 650 oddTabLitP39N29 +
      (gramNodeWeight 39 30 : ℤ) * pairsWide 650 oddTabLitP39N30 +
      (gramNodeWeight 39 31 : ℤ) * pairsWide 650 oddTabLitP39N31 +
      zBias 256 650))

/-- The panel `39` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP39 : (oddTabPanelLitP39 : ℤ) = oddTabPanelSum 39 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP39N0, oddTabP39N1, oddTabP39N2, oddTabP39N3,
    oddTabP39N4, oddTabP39N5, oddTabP39N6, oddTabP39N7,
    oddTabP39N8, oddTabP39N9, oddTabP39N10, oddTabP39N11,
    oddTabP39N12, oddTabP39N13, oddTabP39N14, oddTabP39N15,
    oddTabP39N16, oddTabP39N17, oddTabP39N18, oddTabP39N19,
    oddTabP39N20, oddTabP39N21, oddTabP39N22, oddTabP39N23,
    oddTabP39N24, oddTabP39N25, oddTabP39N26, oddTabP39N27,
    oddTabP39N28, oddTabP39N29, oddTabP39N30, oddTabP39N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
