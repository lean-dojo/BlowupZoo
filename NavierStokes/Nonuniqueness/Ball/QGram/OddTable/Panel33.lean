/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P33G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P33G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P33G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P33G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P33G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P33G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P33G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P33G3

/-!
# The odd table kernel on panel `33`

The flags of the `32` nodes of panel `33` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `33`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP33 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 33 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP33N0, oddTabFlagP33N1, oddTabFlagP33N2, oddTabFlagP33N3,
    oddTabFlagP33N4, oddTabFlagP33N5, oddTabFlagP33N6, oddTabFlagP33N7,
    oddTabFlagP33N8, oddTabFlagP33N9, oddTabFlagP33N10, oddTabFlagP33N11,
    oddTabFlagP33N12, oddTabFlagP33N13, oddTabFlagP33N14, oddTabFlagP33N15,
    oddTabFlagP33N16, oddTabFlagP33N17, oddTabFlagP33N18, oddTabFlagP33N19,
    oddTabFlagP33N20, oddTabFlagP33N21, oddTabFlagP33N22, oddTabFlagP33N23,
    oddTabFlagP33N24, oddTabFlagP33N25, oddTabFlagP33N26, oddTabFlagP33N27,
    oddTabFlagP33N28, oddTabFlagP33N29, oddTabFlagP33N30, oddTabFlagP33N31]

/-- The pair rows of the `32` nodes of panel `33` with the node weights, plus the bias. -/
def oddTabPanelLitP33 : ℕ := precomputed% 20800 0x62a7097531610a7f
  computed_nat% (Int.toNat (
      (gramNodeWeight 33 0 : ℤ) * pairsWide 650 oddTabLitP33N0 +
      (gramNodeWeight 33 1 : ℤ) * pairsWide 650 oddTabLitP33N1 +
      (gramNodeWeight 33 2 : ℤ) * pairsWide 650 oddTabLitP33N2 +
      (gramNodeWeight 33 3 : ℤ) * pairsWide 650 oddTabLitP33N3 +
      (gramNodeWeight 33 4 : ℤ) * pairsWide 650 oddTabLitP33N4 +
      (gramNodeWeight 33 5 : ℤ) * pairsWide 650 oddTabLitP33N5 +
      (gramNodeWeight 33 6 : ℤ) * pairsWide 650 oddTabLitP33N6 +
      (gramNodeWeight 33 7 : ℤ) * pairsWide 650 oddTabLitP33N7 +
      (gramNodeWeight 33 8 : ℤ) * pairsWide 650 oddTabLitP33N8 +
      (gramNodeWeight 33 9 : ℤ) * pairsWide 650 oddTabLitP33N9 +
      (gramNodeWeight 33 10 : ℤ) * pairsWide 650 oddTabLitP33N10 +
      (gramNodeWeight 33 11 : ℤ) * pairsWide 650 oddTabLitP33N11 +
      (gramNodeWeight 33 12 : ℤ) * pairsWide 650 oddTabLitP33N12 +
      (gramNodeWeight 33 13 : ℤ) * pairsWide 650 oddTabLitP33N13 +
      (gramNodeWeight 33 14 : ℤ) * pairsWide 650 oddTabLitP33N14 +
      (gramNodeWeight 33 15 : ℤ) * pairsWide 650 oddTabLitP33N15 +
      (gramNodeWeight 33 16 : ℤ) * pairsWide 650 oddTabLitP33N16 +
      (gramNodeWeight 33 17 : ℤ) * pairsWide 650 oddTabLitP33N17 +
      (gramNodeWeight 33 18 : ℤ) * pairsWide 650 oddTabLitP33N18 +
      (gramNodeWeight 33 19 : ℤ) * pairsWide 650 oddTabLitP33N19 +
      (gramNodeWeight 33 20 : ℤ) * pairsWide 650 oddTabLitP33N20 +
      (gramNodeWeight 33 21 : ℤ) * pairsWide 650 oddTabLitP33N21 +
      (gramNodeWeight 33 22 : ℤ) * pairsWide 650 oddTabLitP33N22 +
      (gramNodeWeight 33 23 : ℤ) * pairsWide 650 oddTabLitP33N23 +
      (gramNodeWeight 33 24 : ℤ) * pairsWide 650 oddTabLitP33N24 +
      (gramNodeWeight 33 25 : ℤ) * pairsWide 650 oddTabLitP33N25 +
      (gramNodeWeight 33 26 : ℤ) * pairsWide 650 oddTabLitP33N26 +
      (gramNodeWeight 33 27 : ℤ) * pairsWide 650 oddTabLitP33N27 +
      (gramNodeWeight 33 28 : ℤ) * pairsWide 650 oddTabLitP33N28 +
      (gramNodeWeight 33 29 : ℤ) * pairsWide 650 oddTabLitP33N29 +
      (gramNodeWeight 33 30 : ℤ) * pairsWide 650 oddTabLitP33N30 +
      (gramNodeWeight 33 31 : ℤ) * pairsWide 650 oddTabLitP33N31 +
      zBias 256 650))

/-- The panel `33` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP33 : (oddTabPanelLitP33 : ℤ) = oddTabPanelSum 33 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP33N0, oddTabP33N1, oddTabP33N2, oddTabP33N3,
    oddTabP33N4, oddTabP33N5, oddTabP33N6, oddTabP33N7,
    oddTabP33N8, oddTabP33N9, oddTabP33N10, oddTabP33N11,
    oddTabP33N12, oddTabP33N13, oddTabP33N14, oddTabP33N15,
    oddTabP33N16, oddTabP33N17, oddTabP33N18, oddTabP33N19,
    oddTabP33N20, oddTabP33N21, oddTabP33N22, oddTabP33N23,
    oddTabP33N24, oddTabP33N25, oddTabP33N26, oddTabP33N27,
    oddTabP33N28, oddTabP33N29, oddTabP33N30, oddTabP33N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
