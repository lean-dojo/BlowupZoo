/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P36G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P36G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P36G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P36G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P36G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P36G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P36G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P36G3

/-!
# The odd table kernel on panel `36`

The flags of the `32` nodes of panel `36` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `36`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP36 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 36 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP36N0, oddTabFlagP36N1, oddTabFlagP36N2, oddTabFlagP36N3,
    oddTabFlagP36N4, oddTabFlagP36N5, oddTabFlagP36N6, oddTabFlagP36N7,
    oddTabFlagP36N8, oddTabFlagP36N9, oddTabFlagP36N10, oddTabFlagP36N11,
    oddTabFlagP36N12, oddTabFlagP36N13, oddTabFlagP36N14, oddTabFlagP36N15,
    oddTabFlagP36N16, oddTabFlagP36N17, oddTabFlagP36N18, oddTabFlagP36N19,
    oddTabFlagP36N20, oddTabFlagP36N21, oddTabFlagP36N22, oddTabFlagP36N23,
    oddTabFlagP36N24, oddTabFlagP36N25, oddTabFlagP36N26, oddTabFlagP36N27,
    oddTabFlagP36N28, oddTabFlagP36N29, oddTabFlagP36N30, oddTabFlagP36N31]

/-- The pair rows of the `32` nodes of panel `36` with the node weights, plus the bias. -/
def oddTabPanelLitP36 : ℕ := precomputed% 20800 0x9ea0dfa1017ee817
  computed_nat% (Int.toNat (
      (gramNodeWeight 36 0 : ℤ) * pairsWide 650 oddTabLitP36N0 +
      (gramNodeWeight 36 1 : ℤ) * pairsWide 650 oddTabLitP36N1 +
      (gramNodeWeight 36 2 : ℤ) * pairsWide 650 oddTabLitP36N2 +
      (gramNodeWeight 36 3 : ℤ) * pairsWide 650 oddTabLitP36N3 +
      (gramNodeWeight 36 4 : ℤ) * pairsWide 650 oddTabLitP36N4 +
      (gramNodeWeight 36 5 : ℤ) * pairsWide 650 oddTabLitP36N5 +
      (gramNodeWeight 36 6 : ℤ) * pairsWide 650 oddTabLitP36N6 +
      (gramNodeWeight 36 7 : ℤ) * pairsWide 650 oddTabLitP36N7 +
      (gramNodeWeight 36 8 : ℤ) * pairsWide 650 oddTabLitP36N8 +
      (gramNodeWeight 36 9 : ℤ) * pairsWide 650 oddTabLitP36N9 +
      (gramNodeWeight 36 10 : ℤ) * pairsWide 650 oddTabLitP36N10 +
      (gramNodeWeight 36 11 : ℤ) * pairsWide 650 oddTabLitP36N11 +
      (gramNodeWeight 36 12 : ℤ) * pairsWide 650 oddTabLitP36N12 +
      (gramNodeWeight 36 13 : ℤ) * pairsWide 650 oddTabLitP36N13 +
      (gramNodeWeight 36 14 : ℤ) * pairsWide 650 oddTabLitP36N14 +
      (gramNodeWeight 36 15 : ℤ) * pairsWide 650 oddTabLitP36N15 +
      (gramNodeWeight 36 16 : ℤ) * pairsWide 650 oddTabLitP36N16 +
      (gramNodeWeight 36 17 : ℤ) * pairsWide 650 oddTabLitP36N17 +
      (gramNodeWeight 36 18 : ℤ) * pairsWide 650 oddTabLitP36N18 +
      (gramNodeWeight 36 19 : ℤ) * pairsWide 650 oddTabLitP36N19 +
      (gramNodeWeight 36 20 : ℤ) * pairsWide 650 oddTabLitP36N20 +
      (gramNodeWeight 36 21 : ℤ) * pairsWide 650 oddTabLitP36N21 +
      (gramNodeWeight 36 22 : ℤ) * pairsWide 650 oddTabLitP36N22 +
      (gramNodeWeight 36 23 : ℤ) * pairsWide 650 oddTabLitP36N23 +
      (gramNodeWeight 36 24 : ℤ) * pairsWide 650 oddTabLitP36N24 +
      (gramNodeWeight 36 25 : ℤ) * pairsWide 650 oddTabLitP36N25 +
      (gramNodeWeight 36 26 : ℤ) * pairsWide 650 oddTabLitP36N26 +
      (gramNodeWeight 36 27 : ℤ) * pairsWide 650 oddTabLitP36N27 +
      (gramNodeWeight 36 28 : ℤ) * pairsWide 650 oddTabLitP36N28 +
      (gramNodeWeight 36 29 : ℤ) * pairsWide 650 oddTabLitP36N29 +
      (gramNodeWeight 36 30 : ℤ) * pairsWide 650 oddTabLitP36N30 +
      (gramNodeWeight 36 31 : ℤ) * pairsWide 650 oddTabLitP36N31 +
      zBias 256 650))

/-- The panel `36` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP36 : (oddTabPanelLitP36 : ℤ) = oddTabPanelSum 36 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP36N0, oddTabP36N1, oddTabP36N2, oddTabP36N3,
    oddTabP36N4, oddTabP36N5, oddTabP36N6, oddTabP36N7,
    oddTabP36N8, oddTabP36N9, oddTabP36N10, oddTabP36N11,
    oddTabP36N12, oddTabP36N13, oddTabP36N14, oddTabP36N15,
    oddTabP36N16, oddTabP36N17, oddTabP36N18, oddTabP36N19,
    oddTabP36N20, oddTabP36N21, oddTabP36N22, oddTabP36N23,
    oddTabP36N24, oddTabP36N25, oddTabP36N26, oddTabP36N27,
    oddTabP36N28, oddTabP36N29, oddTabP36N30, oddTabP36N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
