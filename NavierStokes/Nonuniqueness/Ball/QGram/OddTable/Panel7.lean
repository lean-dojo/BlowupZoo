/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P7G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P7G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P7G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P7G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P7G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P7G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P7G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P7G3

/-!
# The odd table kernel on panel `7`

The flags of the `32` nodes of panel `7` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `7`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP7 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 7 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP7N0, oddTabFlagP7N1, oddTabFlagP7N2, oddTabFlagP7N3,
    oddTabFlagP7N4, oddTabFlagP7N5, oddTabFlagP7N6, oddTabFlagP7N7,
    oddTabFlagP7N8, oddTabFlagP7N9, oddTabFlagP7N10, oddTabFlagP7N11,
    oddTabFlagP7N12, oddTabFlagP7N13, oddTabFlagP7N14, oddTabFlagP7N15,
    oddTabFlagP7N16, oddTabFlagP7N17, oddTabFlagP7N18, oddTabFlagP7N19,
    oddTabFlagP7N20, oddTabFlagP7N21, oddTabFlagP7N22, oddTabFlagP7N23,
    oddTabFlagP7N24, oddTabFlagP7N25, oddTabFlagP7N26, oddTabFlagP7N27,
    oddTabFlagP7N28, oddTabFlagP7N29, oddTabFlagP7N30, oddTabFlagP7N31]

/-- The pair rows of the `32` nodes of panel `7` with the node weights, plus the bias. -/
def oddTabPanelLitP7 : ℕ := precomputed% 20800 0xaf255c486fc6e43f
  computed_nat% (Int.toNat (
      (gramNodeWeight 7 0 : ℤ) * pairsWide 650 oddTabLitP7N0 +
      (gramNodeWeight 7 1 : ℤ) * pairsWide 650 oddTabLitP7N1 +
      (gramNodeWeight 7 2 : ℤ) * pairsWide 650 oddTabLitP7N2 +
      (gramNodeWeight 7 3 : ℤ) * pairsWide 650 oddTabLitP7N3 +
      (gramNodeWeight 7 4 : ℤ) * pairsWide 650 oddTabLitP7N4 +
      (gramNodeWeight 7 5 : ℤ) * pairsWide 650 oddTabLitP7N5 +
      (gramNodeWeight 7 6 : ℤ) * pairsWide 650 oddTabLitP7N6 +
      (gramNodeWeight 7 7 : ℤ) * pairsWide 650 oddTabLitP7N7 +
      (gramNodeWeight 7 8 : ℤ) * pairsWide 650 oddTabLitP7N8 +
      (gramNodeWeight 7 9 : ℤ) * pairsWide 650 oddTabLitP7N9 +
      (gramNodeWeight 7 10 : ℤ) * pairsWide 650 oddTabLitP7N10 +
      (gramNodeWeight 7 11 : ℤ) * pairsWide 650 oddTabLitP7N11 +
      (gramNodeWeight 7 12 : ℤ) * pairsWide 650 oddTabLitP7N12 +
      (gramNodeWeight 7 13 : ℤ) * pairsWide 650 oddTabLitP7N13 +
      (gramNodeWeight 7 14 : ℤ) * pairsWide 650 oddTabLitP7N14 +
      (gramNodeWeight 7 15 : ℤ) * pairsWide 650 oddTabLitP7N15 +
      (gramNodeWeight 7 16 : ℤ) * pairsWide 650 oddTabLitP7N16 +
      (gramNodeWeight 7 17 : ℤ) * pairsWide 650 oddTabLitP7N17 +
      (gramNodeWeight 7 18 : ℤ) * pairsWide 650 oddTabLitP7N18 +
      (gramNodeWeight 7 19 : ℤ) * pairsWide 650 oddTabLitP7N19 +
      (gramNodeWeight 7 20 : ℤ) * pairsWide 650 oddTabLitP7N20 +
      (gramNodeWeight 7 21 : ℤ) * pairsWide 650 oddTabLitP7N21 +
      (gramNodeWeight 7 22 : ℤ) * pairsWide 650 oddTabLitP7N22 +
      (gramNodeWeight 7 23 : ℤ) * pairsWide 650 oddTabLitP7N23 +
      (gramNodeWeight 7 24 : ℤ) * pairsWide 650 oddTabLitP7N24 +
      (gramNodeWeight 7 25 : ℤ) * pairsWide 650 oddTabLitP7N25 +
      (gramNodeWeight 7 26 : ℤ) * pairsWide 650 oddTabLitP7N26 +
      (gramNodeWeight 7 27 : ℤ) * pairsWide 650 oddTabLitP7N27 +
      (gramNodeWeight 7 28 : ℤ) * pairsWide 650 oddTabLitP7N28 +
      (gramNodeWeight 7 29 : ℤ) * pairsWide 650 oddTabLitP7N29 +
      (gramNodeWeight 7 30 : ℤ) * pairsWide 650 oddTabLitP7N30 +
      (gramNodeWeight 7 31 : ℤ) * pairsWide 650 oddTabLitP7N31 +
      zBias 256 650))

/-- The panel `7` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP7 : (oddTabPanelLitP7 : ℤ) = oddTabPanelSum 7 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP7N0, oddTabP7N1, oddTabP7N2, oddTabP7N3,
    oddTabP7N4, oddTabP7N5, oddTabP7N6, oddTabP7N7,
    oddTabP7N8, oddTabP7N9, oddTabP7N10, oddTabP7N11,
    oddTabP7N12, oddTabP7N13, oddTabP7N14, oddTabP7N15,
    oddTabP7N16, oddTabP7N17, oddTabP7N18, oddTabP7N19,
    oddTabP7N20, oddTabP7N21, oddTabP7N22, oddTabP7N23,
    oddTabP7N24, oddTabP7N25, oddTabP7N26, oddTabP7N27,
    oddTabP7N28, oddTabP7N29, oddTabP7N30, oddTabP7N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
