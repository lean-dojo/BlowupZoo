/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P21G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P21G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P21G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P21G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P21G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P21G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P21G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P21G3

/-!
# The odd table kernel on panel `21`

The flags of the `32` nodes of panel `21` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `21`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP21 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 21 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP21N0, oddTabFlagP21N1, oddTabFlagP21N2, oddTabFlagP21N3,
    oddTabFlagP21N4, oddTabFlagP21N5, oddTabFlagP21N6, oddTabFlagP21N7,
    oddTabFlagP21N8, oddTabFlagP21N9, oddTabFlagP21N10, oddTabFlagP21N11,
    oddTabFlagP21N12, oddTabFlagP21N13, oddTabFlagP21N14, oddTabFlagP21N15,
    oddTabFlagP21N16, oddTabFlagP21N17, oddTabFlagP21N18, oddTabFlagP21N19,
    oddTabFlagP21N20, oddTabFlagP21N21, oddTabFlagP21N22, oddTabFlagP21N23,
    oddTabFlagP21N24, oddTabFlagP21N25, oddTabFlagP21N26, oddTabFlagP21N27,
    oddTabFlagP21N28, oddTabFlagP21N29, oddTabFlagP21N30, oddTabFlagP21N31]

/-- The pair rows of the `32` nodes of panel `21` with the node weights, plus the bias. -/
def oddTabPanelLitP21 : ℕ := precomputed% 20800 0x6e16f74e3cbb21cf
  computed_nat% (Int.toNat (
      (gramNodeWeight 21 0 : ℤ) * pairsWide 650 oddTabLitP21N0 +
      (gramNodeWeight 21 1 : ℤ) * pairsWide 650 oddTabLitP21N1 +
      (gramNodeWeight 21 2 : ℤ) * pairsWide 650 oddTabLitP21N2 +
      (gramNodeWeight 21 3 : ℤ) * pairsWide 650 oddTabLitP21N3 +
      (gramNodeWeight 21 4 : ℤ) * pairsWide 650 oddTabLitP21N4 +
      (gramNodeWeight 21 5 : ℤ) * pairsWide 650 oddTabLitP21N5 +
      (gramNodeWeight 21 6 : ℤ) * pairsWide 650 oddTabLitP21N6 +
      (gramNodeWeight 21 7 : ℤ) * pairsWide 650 oddTabLitP21N7 +
      (gramNodeWeight 21 8 : ℤ) * pairsWide 650 oddTabLitP21N8 +
      (gramNodeWeight 21 9 : ℤ) * pairsWide 650 oddTabLitP21N9 +
      (gramNodeWeight 21 10 : ℤ) * pairsWide 650 oddTabLitP21N10 +
      (gramNodeWeight 21 11 : ℤ) * pairsWide 650 oddTabLitP21N11 +
      (gramNodeWeight 21 12 : ℤ) * pairsWide 650 oddTabLitP21N12 +
      (gramNodeWeight 21 13 : ℤ) * pairsWide 650 oddTabLitP21N13 +
      (gramNodeWeight 21 14 : ℤ) * pairsWide 650 oddTabLitP21N14 +
      (gramNodeWeight 21 15 : ℤ) * pairsWide 650 oddTabLitP21N15 +
      (gramNodeWeight 21 16 : ℤ) * pairsWide 650 oddTabLitP21N16 +
      (gramNodeWeight 21 17 : ℤ) * pairsWide 650 oddTabLitP21N17 +
      (gramNodeWeight 21 18 : ℤ) * pairsWide 650 oddTabLitP21N18 +
      (gramNodeWeight 21 19 : ℤ) * pairsWide 650 oddTabLitP21N19 +
      (gramNodeWeight 21 20 : ℤ) * pairsWide 650 oddTabLitP21N20 +
      (gramNodeWeight 21 21 : ℤ) * pairsWide 650 oddTabLitP21N21 +
      (gramNodeWeight 21 22 : ℤ) * pairsWide 650 oddTabLitP21N22 +
      (gramNodeWeight 21 23 : ℤ) * pairsWide 650 oddTabLitP21N23 +
      (gramNodeWeight 21 24 : ℤ) * pairsWide 650 oddTabLitP21N24 +
      (gramNodeWeight 21 25 : ℤ) * pairsWide 650 oddTabLitP21N25 +
      (gramNodeWeight 21 26 : ℤ) * pairsWide 650 oddTabLitP21N26 +
      (gramNodeWeight 21 27 : ℤ) * pairsWide 650 oddTabLitP21N27 +
      (gramNodeWeight 21 28 : ℤ) * pairsWide 650 oddTabLitP21N28 +
      (gramNodeWeight 21 29 : ℤ) * pairsWide 650 oddTabLitP21N29 +
      (gramNodeWeight 21 30 : ℤ) * pairsWide 650 oddTabLitP21N30 +
      (gramNodeWeight 21 31 : ℤ) * pairsWide 650 oddTabLitP21N31 +
      zBias 256 650))

/-- The panel `21` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP21 : (oddTabPanelLitP21 : ℤ) = oddTabPanelSum 21 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP21N0, oddTabP21N1, oddTabP21N2, oddTabP21N3,
    oddTabP21N4, oddTabP21N5, oddTabP21N6, oddTabP21N7,
    oddTabP21N8, oddTabP21N9, oddTabP21N10, oddTabP21N11,
    oddTabP21N12, oddTabP21N13, oddTabP21N14, oddTabP21N15,
    oddTabP21N16, oddTabP21N17, oddTabP21N18, oddTabP21N19,
    oddTabP21N20, oddTabP21N21, oddTabP21N22, oddTabP21N23,
    oddTabP21N24, oddTabP21N25, oddTabP21N26, oddTabP21N27,
    oddTabP21N28, oddTabP21N29, oddTabP21N30, oddTabP21N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
