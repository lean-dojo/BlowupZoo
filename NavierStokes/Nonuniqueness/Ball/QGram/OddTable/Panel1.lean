/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P1G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P1G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P1G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P1G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P1G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P1G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P1G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P1G3

/-!
# The odd table kernel on panel `1`

The flags of the `32` nodes of panel `1` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `1`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP1 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 1 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP1N0, oddTabFlagP1N1, oddTabFlagP1N2, oddTabFlagP1N3,
    oddTabFlagP1N4, oddTabFlagP1N5, oddTabFlagP1N6, oddTabFlagP1N7,
    oddTabFlagP1N8, oddTabFlagP1N9, oddTabFlagP1N10, oddTabFlagP1N11,
    oddTabFlagP1N12, oddTabFlagP1N13, oddTabFlagP1N14, oddTabFlagP1N15,
    oddTabFlagP1N16, oddTabFlagP1N17, oddTabFlagP1N18, oddTabFlagP1N19,
    oddTabFlagP1N20, oddTabFlagP1N21, oddTabFlagP1N22, oddTabFlagP1N23,
    oddTabFlagP1N24, oddTabFlagP1N25, oddTabFlagP1N26, oddTabFlagP1N27,
    oddTabFlagP1N28, oddTabFlagP1N29, oddTabFlagP1N30, oddTabFlagP1N31]

/-- The pair rows of the `32` nodes of panel `1` with the node weights, plus the bias. -/
def oddTabPanelLitP1 : ℕ := precomputed% 20800 0x40d35c6a45a57210
  computed_nat% (Int.toNat (
      (gramNodeWeight 1 0 : ℤ) * pairsWide 650 oddTabLitP1N0 +
      (gramNodeWeight 1 1 : ℤ) * pairsWide 650 oddTabLitP1N1 +
      (gramNodeWeight 1 2 : ℤ) * pairsWide 650 oddTabLitP1N2 +
      (gramNodeWeight 1 3 : ℤ) * pairsWide 650 oddTabLitP1N3 +
      (gramNodeWeight 1 4 : ℤ) * pairsWide 650 oddTabLitP1N4 +
      (gramNodeWeight 1 5 : ℤ) * pairsWide 650 oddTabLitP1N5 +
      (gramNodeWeight 1 6 : ℤ) * pairsWide 650 oddTabLitP1N6 +
      (gramNodeWeight 1 7 : ℤ) * pairsWide 650 oddTabLitP1N7 +
      (gramNodeWeight 1 8 : ℤ) * pairsWide 650 oddTabLitP1N8 +
      (gramNodeWeight 1 9 : ℤ) * pairsWide 650 oddTabLitP1N9 +
      (gramNodeWeight 1 10 : ℤ) * pairsWide 650 oddTabLitP1N10 +
      (gramNodeWeight 1 11 : ℤ) * pairsWide 650 oddTabLitP1N11 +
      (gramNodeWeight 1 12 : ℤ) * pairsWide 650 oddTabLitP1N12 +
      (gramNodeWeight 1 13 : ℤ) * pairsWide 650 oddTabLitP1N13 +
      (gramNodeWeight 1 14 : ℤ) * pairsWide 650 oddTabLitP1N14 +
      (gramNodeWeight 1 15 : ℤ) * pairsWide 650 oddTabLitP1N15 +
      (gramNodeWeight 1 16 : ℤ) * pairsWide 650 oddTabLitP1N16 +
      (gramNodeWeight 1 17 : ℤ) * pairsWide 650 oddTabLitP1N17 +
      (gramNodeWeight 1 18 : ℤ) * pairsWide 650 oddTabLitP1N18 +
      (gramNodeWeight 1 19 : ℤ) * pairsWide 650 oddTabLitP1N19 +
      (gramNodeWeight 1 20 : ℤ) * pairsWide 650 oddTabLitP1N20 +
      (gramNodeWeight 1 21 : ℤ) * pairsWide 650 oddTabLitP1N21 +
      (gramNodeWeight 1 22 : ℤ) * pairsWide 650 oddTabLitP1N22 +
      (gramNodeWeight 1 23 : ℤ) * pairsWide 650 oddTabLitP1N23 +
      (gramNodeWeight 1 24 : ℤ) * pairsWide 650 oddTabLitP1N24 +
      (gramNodeWeight 1 25 : ℤ) * pairsWide 650 oddTabLitP1N25 +
      (gramNodeWeight 1 26 : ℤ) * pairsWide 650 oddTabLitP1N26 +
      (gramNodeWeight 1 27 : ℤ) * pairsWide 650 oddTabLitP1N27 +
      (gramNodeWeight 1 28 : ℤ) * pairsWide 650 oddTabLitP1N28 +
      (gramNodeWeight 1 29 : ℤ) * pairsWide 650 oddTabLitP1N29 +
      (gramNodeWeight 1 30 : ℤ) * pairsWide 650 oddTabLitP1N30 +
      (gramNodeWeight 1 31 : ℤ) * pairsWide 650 oddTabLitP1N31 +
      zBias 256 650))

/-- The panel `1` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP1 : (oddTabPanelLitP1 : ℤ) = oddTabPanelSum 1 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP1N0, oddTabP1N1, oddTabP1N2, oddTabP1N3,
    oddTabP1N4, oddTabP1N5, oddTabP1N6, oddTabP1N7,
    oddTabP1N8, oddTabP1N9, oddTabP1N10, oddTabP1N11,
    oddTabP1N12, oddTabP1N13, oddTabP1N14, oddTabP1N15,
    oddTabP1N16, oddTabP1N17, oddTabP1N18, oddTabP1N19,
    oddTabP1N20, oddTabP1N21, oddTabP1N22, oddTabP1N23,
    oddTabP1N24, oddTabP1N25, oddTabP1N26, oddTabP1N27,
    oddTabP1N28, oddTabP1N29, oddTabP1N30, oddTabP1N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
