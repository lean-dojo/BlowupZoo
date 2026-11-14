/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P12G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P12G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P12G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P12G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P12G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P12G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P12G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P12G3

/-!
# The odd table kernel on panel `12`

The flags of the `32` nodes of panel `12` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `12`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP12 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 12 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP12N0, oddTabFlagP12N1, oddTabFlagP12N2, oddTabFlagP12N3,
    oddTabFlagP12N4, oddTabFlagP12N5, oddTabFlagP12N6, oddTabFlagP12N7,
    oddTabFlagP12N8, oddTabFlagP12N9, oddTabFlagP12N10, oddTabFlagP12N11,
    oddTabFlagP12N12, oddTabFlagP12N13, oddTabFlagP12N14, oddTabFlagP12N15,
    oddTabFlagP12N16, oddTabFlagP12N17, oddTabFlagP12N18, oddTabFlagP12N19,
    oddTabFlagP12N20, oddTabFlagP12N21, oddTabFlagP12N22, oddTabFlagP12N23,
    oddTabFlagP12N24, oddTabFlagP12N25, oddTabFlagP12N26, oddTabFlagP12N27,
    oddTabFlagP12N28, oddTabFlagP12N29, oddTabFlagP12N30, oddTabFlagP12N31]

/-- The pair rows of the `32` nodes of panel `12` with the node weights, plus the bias. -/
def oddTabPanelLitP12 : ℕ := precomputed% 20800 0x3e52f15fafa46e03
  computed_nat% (Int.toNat (
      (gramNodeWeight 12 0 : ℤ) * pairsWide 650 oddTabLitP12N0 +
      (gramNodeWeight 12 1 : ℤ) * pairsWide 650 oddTabLitP12N1 +
      (gramNodeWeight 12 2 : ℤ) * pairsWide 650 oddTabLitP12N2 +
      (gramNodeWeight 12 3 : ℤ) * pairsWide 650 oddTabLitP12N3 +
      (gramNodeWeight 12 4 : ℤ) * pairsWide 650 oddTabLitP12N4 +
      (gramNodeWeight 12 5 : ℤ) * pairsWide 650 oddTabLitP12N5 +
      (gramNodeWeight 12 6 : ℤ) * pairsWide 650 oddTabLitP12N6 +
      (gramNodeWeight 12 7 : ℤ) * pairsWide 650 oddTabLitP12N7 +
      (gramNodeWeight 12 8 : ℤ) * pairsWide 650 oddTabLitP12N8 +
      (gramNodeWeight 12 9 : ℤ) * pairsWide 650 oddTabLitP12N9 +
      (gramNodeWeight 12 10 : ℤ) * pairsWide 650 oddTabLitP12N10 +
      (gramNodeWeight 12 11 : ℤ) * pairsWide 650 oddTabLitP12N11 +
      (gramNodeWeight 12 12 : ℤ) * pairsWide 650 oddTabLitP12N12 +
      (gramNodeWeight 12 13 : ℤ) * pairsWide 650 oddTabLitP12N13 +
      (gramNodeWeight 12 14 : ℤ) * pairsWide 650 oddTabLitP12N14 +
      (gramNodeWeight 12 15 : ℤ) * pairsWide 650 oddTabLitP12N15 +
      (gramNodeWeight 12 16 : ℤ) * pairsWide 650 oddTabLitP12N16 +
      (gramNodeWeight 12 17 : ℤ) * pairsWide 650 oddTabLitP12N17 +
      (gramNodeWeight 12 18 : ℤ) * pairsWide 650 oddTabLitP12N18 +
      (gramNodeWeight 12 19 : ℤ) * pairsWide 650 oddTabLitP12N19 +
      (gramNodeWeight 12 20 : ℤ) * pairsWide 650 oddTabLitP12N20 +
      (gramNodeWeight 12 21 : ℤ) * pairsWide 650 oddTabLitP12N21 +
      (gramNodeWeight 12 22 : ℤ) * pairsWide 650 oddTabLitP12N22 +
      (gramNodeWeight 12 23 : ℤ) * pairsWide 650 oddTabLitP12N23 +
      (gramNodeWeight 12 24 : ℤ) * pairsWide 650 oddTabLitP12N24 +
      (gramNodeWeight 12 25 : ℤ) * pairsWide 650 oddTabLitP12N25 +
      (gramNodeWeight 12 26 : ℤ) * pairsWide 650 oddTabLitP12N26 +
      (gramNodeWeight 12 27 : ℤ) * pairsWide 650 oddTabLitP12N27 +
      (gramNodeWeight 12 28 : ℤ) * pairsWide 650 oddTabLitP12N28 +
      (gramNodeWeight 12 29 : ℤ) * pairsWide 650 oddTabLitP12N29 +
      (gramNodeWeight 12 30 : ℤ) * pairsWide 650 oddTabLitP12N30 +
      (gramNodeWeight 12 31 : ℤ) * pairsWide 650 oddTabLitP12N31 +
      zBias 256 650))

/-- The panel `12` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP12 : (oddTabPanelLitP12 : ℤ) = oddTabPanelSum 12 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP12N0, oddTabP12N1, oddTabP12N2, oddTabP12N3,
    oddTabP12N4, oddTabP12N5, oddTabP12N6, oddTabP12N7,
    oddTabP12N8, oddTabP12N9, oddTabP12N10, oddTabP12N11,
    oddTabP12N12, oddTabP12N13, oddTabP12N14, oddTabP12N15,
    oddTabP12N16, oddTabP12N17, oddTabP12N18, oddTabP12N19,
    oddTabP12N20, oddTabP12N21, oddTabP12N22, oddTabP12N23,
    oddTabP12N24, oddTabP12N25, oddTabP12N26, oddTabP12N27,
    oddTabP12N28, oddTabP12N29, oddTabP12N30, oddTabP12N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
