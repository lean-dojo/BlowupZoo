/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P31G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P31G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P31G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P31G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P31G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P31G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P31G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P31G3

/-!
# The odd table kernel on panel `31`

The flags of the `32` nodes of panel `31` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `31`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP31 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 31 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP31N0, oddTabFlagP31N1, oddTabFlagP31N2, oddTabFlagP31N3,
    oddTabFlagP31N4, oddTabFlagP31N5, oddTabFlagP31N6, oddTabFlagP31N7,
    oddTabFlagP31N8, oddTabFlagP31N9, oddTabFlagP31N10, oddTabFlagP31N11,
    oddTabFlagP31N12, oddTabFlagP31N13, oddTabFlagP31N14, oddTabFlagP31N15,
    oddTabFlagP31N16, oddTabFlagP31N17, oddTabFlagP31N18, oddTabFlagP31N19,
    oddTabFlagP31N20, oddTabFlagP31N21, oddTabFlagP31N22, oddTabFlagP31N23,
    oddTabFlagP31N24, oddTabFlagP31N25, oddTabFlagP31N26, oddTabFlagP31N27,
    oddTabFlagP31N28, oddTabFlagP31N29, oddTabFlagP31N30, oddTabFlagP31N31]

/-- The pair rows of the `32` nodes of panel `31` with the node weights, plus the bias. -/
def oddTabPanelLitP31 : ℕ := precomputed% 20800 0x51b8c3e4bffc2145
  computed_nat% (Int.toNat (
      (gramNodeWeight 31 0 : ℤ) * pairsWide 650 oddTabLitP31N0 +
      (gramNodeWeight 31 1 : ℤ) * pairsWide 650 oddTabLitP31N1 +
      (gramNodeWeight 31 2 : ℤ) * pairsWide 650 oddTabLitP31N2 +
      (gramNodeWeight 31 3 : ℤ) * pairsWide 650 oddTabLitP31N3 +
      (gramNodeWeight 31 4 : ℤ) * pairsWide 650 oddTabLitP31N4 +
      (gramNodeWeight 31 5 : ℤ) * pairsWide 650 oddTabLitP31N5 +
      (gramNodeWeight 31 6 : ℤ) * pairsWide 650 oddTabLitP31N6 +
      (gramNodeWeight 31 7 : ℤ) * pairsWide 650 oddTabLitP31N7 +
      (gramNodeWeight 31 8 : ℤ) * pairsWide 650 oddTabLitP31N8 +
      (gramNodeWeight 31 9 : ℤ) * pairsWide 650 oddTabLitP31N9 +
      (gramNodeWeight 31 10 : ℤ) * pairsWide 650 oddTabLitP31N10 +
      (gramNodeWeight 31 11 : ℤ) * pairsWide 650 oddTabLitP31N11 +
      (gramNodeWeight 31 12 : ℤ) * pairsWide 650 oddTabLitP31N12 +
      (gramNodeWeight 31 13 : ℤ) * pairsWide 650 oddTabLitP31N13 +
      (gramNodeWeight 31 14 : ℤ) * pairsWide 650 oddTabLitP31N14 +
      (gramNodeWeight 31 15 : ℤ) * pairsWide 650 oddTabLitP31N15 +
      (gramNodeWeight 31 16 : ℤ) * pairsWide 650 oddTabLitP31N16 +
      (gramNodeWeight 31 17 : ℤ) * pairsWide 650 oddTabLitP31N17 +
      (gramNodeWeight 31 18 : ℤ) * pairsWide 650 oddTabLitP31N18 +
      (gramNodeWeight 31 19 : ℤ) * pairsWide 650 oddTabLitP31N19 +
      (gramNodeWeight 31 20 : ℤ) * pairsWide 650 oddTabLitP31N20 +
      (gramNodeWeight 31 21 : ℤ) * pairsWide 650 oddTabLitP31N21 +
      (gramNodeWeight 31 22 : ℤ) * pairsWide 650 oddTabLitP31N22 +
      (gramNodeWeight 31 23 : ℤ) * pairsWide 650 oddTabLitP31N23 +
      (gramNodeWeight 31 24 : ℤ) * pairsWide 650 oddTabLitP31N24 +
      (gramNodeWeight 31 25 : ℤ) * pairsWide 650 oddTabLitP31N25 +
      (gramNodeWeight 31 26 : ℤ) * pairsWide 650 oddTabLitP31N26 +
      (gramNodeWeight 31 27 : ℤ) * pairsWide 650 oddTabLitP31N27 +
      (gramNodeWeight 31 28 : ℤ) * pairsWide 650 oddTabLitP31N28 +
      (gramNodeWeight 31 29 : ℤ) * pairsWide 650 oddTabLitP31N29 +
      (gramNodeWeight 31 30 : ℤ) * pairsWide 650 oddTabLitP31N30 +
      (gramNodeWeight 31 31 : ℤ) * pairsWide 650 oddTabLitP31N31 +
      zBias 256 650))

/-- The panel `31` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP31 : (oddTabPanelLitP31 : ℤ) = oddTabPanelSum 31 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP31N0, oddTabP31N1, oddTabP31N2, oddTabP31N3,
    oddTabP31N4, oddTabP31N5, oddTabP31N6, oddTabP31N7,
    oddTabP31N8, oddTabP31N9, oddTabP31N10, oddTabP31N11,
    oddTabP31N12, oddTabP31N13, oddTabP31N14, oddTabP31N15,
    oddTabP31N16, oddTabP31N17, oddTabP31N18, oddTabP31N19,
    oddTabP31N20, oddTabP31N21, oddTabP31N22, oddTabP31N23,
    oddTabP31N24, oddTabP31N25, oddTabP31N26, oddTabP31N27,
    oddTabP31N28, oddTabP31N29, oddTabP31N30, oddTabP31N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
