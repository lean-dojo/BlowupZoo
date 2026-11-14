/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P10G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P10G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P10G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P10G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P10G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P10G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P10G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P10G3

/-!
# The odd table kernel on panel `10`

The flags of the `32` nodes of panel `10` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `10`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP10 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 10 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP10N0, oddTabFlagP10N1, oddTabFlagP10N2, oddTabFlagP10N3,
    oddTabFlagP10N4, oddTabFlagP10N5, oddTabFlagP10N6, oddTabFlagP10N7,
    oddTabFlagP10N8, oddTabFlagP10N9, oddTabFlagP10N10, oddTabFlagP10N11,
    oddTabFlagP10N12, oddTabFlagP10N13, oddTabFlagP10N14, oddTabFlagP10N15,
    oddTabFlagP10N16, oddTabFlagP10N17, oddTabFlagP10N18, oddTabFlagP10N19,
    oddTabFlagP10N20, oddTabFlagP10N21, oddTabFlagP10N22, oddTabFlagP10N23,
    oddTabFlagP10N24, oddTabFlagP10N25, oddTabFlagP10N26, oddTabFlagP10N27,
    oddTabFlagP10N28, oddTabFlagP10N29, oddTabFlagP10N30, oddTabFlagP10N31]

/-- The pair rows of the `32` nodes of panel `10` with the node weights, plus the bias. -/
def oddTabPanelLitP10 : ℕ := precomputed% 20800 0x9434926f9f403b32
  computed_nat% (Int.toNat (
      (gramNodeWeight 10 0 : ℤ) * pairsWide 650 oddTabLitP10N0 +
      (gramNodeWeight 10 1 : ℤ) * pairsWide 650 oddTabLitP10N1 +
      (gramNodeWeight 10 2 : ℤ) * pairsWide 650 oddTabLitP10N2 +
      (gramNodeWeight 10 3 : ℤ) * pairsWide 650 oddTabLitP10N3 +
      (gramNodeWeight 10 4 : ℤ) * pairsWide 650 oddTabLitP10N4 +
      (gramNodeWeight 10 5 : ℤ) * pairsWide 650 oddTabLitP10N5 +
      (gramNodeWeight 10 6 : ℤ) * pairsWide 650 oddTabLitP10N6 +
      (gramNodeWeight 10 7 : ℤ) * pairsWide 650 oddTabLitP10N7 +
      (gramNodeWeight 10 8 : ℤ) * pairsWide 650 oddTabLitP10N8 +
      (gramNodeWeight 10 9 : ℤ) * pairsWide 650 oddTabLitP10N9 +
      (gramNodeWeight 10 10 : ℤ) * pairsWide 650 oddTabLitP10N10 +
      (gramNodeWeight 10 11 : ℤ) * pairsWide 650 oddTabLitP10N11 +
      (gramNodeWeight 10 12 : ℤ) * pairsWide 650 oddTabLitP10N12 +
      (gramNodeWeight 10 13 : ℤ) * pairsWide 650 oddTabLitP10N13 +
      (gramNodeWeight 10 14 : ℤ) * pairsWide 650 oddTabLitP10N14 +
      (gramNodeWeight 10 15 : ℤ) * pairsWide 650 oddTabLitP10N15 +
      (gramNodeWeight 10 16 : ℤ) * pairsWide 650 oddTabLitP10N16 +
      (gramNodeWeight 10 17 : ℤ) * pairsWide 650 oddTabLitP10N17 +
      (gramNodeWeight 10 18 : ℤ) * pairsWide 650 oddTabLitP10N18 +
      (gramNodeWeight 10 19 : ℤ) * pairsWide 650 oddTabLitP10N19 +
      (gramNodeWeight 10 20 : ℤ) * pairsWide 650 oddTabLitP10N20 +
      (gramNodeWeight 10 21 : ℤ) * pairsWide 650 oddTabLitP10N21 +
      (gramNodeWeight 10 22 : ℤ) * pairsWide 650 oddTabLitP10N22 +
      (gramNodeWeight 10 23 : ℤ) * pairsWide 650 oddTabLitP10N23 +
      (gramNodeWeight 10 24 : ℤ) * pairsWide 650 oddTabLitP10N24 +
      (gramNodeWeight 10 25 : ℤ) * pairsWide 650 oddTabLitP10N25 +
      (gramNodeWeight 10 26 : ℤ) * pairsWide 650 oddTabLitP10N26 +
      (gramNodeWeight 10 27 : ℤ) * pairsWide 650 oddTabLitP10N27 +
      (gramNodeWeight 10 28 : ℤ) * pairsWide 650 oddTabLitP10N28 +
      (gramNodeWeight 10 29 : ℤ) * pairsWide 650 oddTabLitP10N29 +
      (gramNodeWeight 10 30 : ℤ) * pairsWide 650 oddTabLitP10N30 +
      (gramNodeWeight 10 31 : ℤ) * pairsWide 650 oddTabLitP10N31 +
      zBias 256 650))

/-- The panel `10` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP10 : (oddTabPanelLitP10 : ℤ) = oddTabPanelSum 10 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP10N0, oddTabP10N1, oddTabP10N2, oddTabP10N3,
    oddTabP10N4, oddTabP10N5, oddTabP10N6, oddTabP10N7,
    oddTabP10N8, oddTabP10N9, oddTabP10N10, oddTabP10N11,
    oddTabP10N12, oddTabP10N13, oddTabP10N14, oddTabP10N15,
    oddTabP10N16, oddTabP10N17, oddTabP10N18, oddTabP10N19,
    oddTabP10N20, oddTabP10N21, oddTabP10N22, oddTabP10N23,
    oddTabP10N24, oddTabP10N25, oddTabP10N26, oddTabP10N27,
    oddTabP10N28, oddTabP10N29, oddTabP10N30, oddTabP10N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
