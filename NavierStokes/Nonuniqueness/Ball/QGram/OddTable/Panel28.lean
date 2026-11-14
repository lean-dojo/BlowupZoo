/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P28G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P28G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P28G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P28G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P28G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P28G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P28G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P28G3

/-!
# The odd table kernel on panel `28`

The flags of the `32` nodes of panel `28` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `28`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP28 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 28 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP28N0, oddTabFlagP28N1, oddTabFlagP28N2, oddTabFlagP28N3,
    oddTabFlagP28N4, oddTabFlagP28N5, oddTabFlagP28N6, oddTabFlagP28N7,
    oddTabFlagP28N8, oddTabFlagP28N9, oddTabFlagP28N10, oddTabFlagP28N11,
    oddTabFlagP28N12, oddTabFlagP28N13, oddTabFlagP28N14, oddTabFlagP28N15,
    oddTabFlagP28N16, oddTabFlagP28N17, oddTabFlagP28N18, oddTabFlagP28N19,
    oddTabFlagP28N20, oddTabFlagP28N21, oddTabFlagP28N22, oddTabFlagP28N23,
    oddTabFlagP28N24, oddTabFlagP28N25, oddTabFlagP28N26, oddTabFlagP28N27,
    oddTabFlagP28N28, oddTabFlagP28N29, oddTabFlagP28N30, oddTabFlagP28N31]

/-- The pair rows of the `32` nodes of panel `28` with the node weights, plus the bias. -/
def oddTabPanelLitP28 : ℕ := precomputed% 20800 0x21d9d92aba2f672b
  computed_nat% (Int.toNat (
      (gramNodeWeight 28 0 : ℤ) * pairsWide 650 oddTabLitP28N0 +
      (gramNodeWeight 28 1 : ℤ) * pairsWide 650 oddTabLitP28N1 +
      (gramNodeWeight 28 2 : ℤ) * pairsWide 650 oddTabLitP28N2 +
      (gramNodeWeight 28 3 : ℤ) * pairsWide 650 oddTabLitP28N3 +
      (gramNodeWeight 28 4 : ℤ) * pairsWide 650 oddTabLitP28N4 +
      (gramNodeWeight 28 5 : ℤ) * pairsWide 650 oddTabLitP28N5 +
      (gramNodeWeight 28 6 : ℤ) * pairsWide 650 oddTabLitP28N6 +
      (gramNodeWeight 28 7 : ℤ) * pairsWide 650 oddTabLitP28N7 +
      (gramNodeWeight 28 8 : ℤ) * pairsWide 650 oddTabLitP28N8 +
      (gramNodeWeight 28 9 : ℤ) * pairsWide 650 oddTabLitP28N9 +
      (gramNodeWeight 28 10 : ℤ) * pairsWide 650 oddTabLitP28N10 +
      (gramNodeWeight 28 11 : ℤ) * pairsWide 650 oddTabLitP28N11 +
      (gramNodeWeight 28 12 : ℤ) * pairsWide 650 oddTabLitP28N12 +
      (gramNodeWeight 28 13 : ℤ) * pairsWide 650 oddTabLitP28N13 +
      (gramNodeWeight 28 14 : ℤ) * pairsWide 650 oddTabLitP28N14 +
      (gramNodeWeight 28 15 : ℤ) * pairsWide 650 oddTabLitP28N15 +
      (gramNodeWeight 28 16 : ℤ) * pairsWide 650 oddTabLitP28N16 +
      (gramNodeWeight 28 17 : ℤ) * pairsWide 650 oddTabLitP28N17 +
      (gramNodeWeight 28 18 : ℤ) * pairsWide 650 oddTabLitP28N18 +
      (gramNodeWeight 28 19 : ℤ) * pairsWide 650 oddTabLitP28N19 +
      (gramNodeWeight 28 20 : ℤ) * pairsWide 650 oddTabLitP28N20 +
      (gramNodeWeight 28 21 : ℤ) * pairsWide 650 oddTabLitP28N21 +
      (gramNodeWeight 28 22 : ℤ) * pairsWide 650 oddTabLitP28N22 +
      (gramNodeWeight 28 23 : ℤ) * pairsWide 650 oddTabLitP28N23 +
      (gramNodeWeight 28 24 : ℤ) * pairsWide 650 oddTabLitP28N24 +
      (gramNodeWeight 28 25 : ℤ) * pairsWide 650 oddTabLitP28N25 +
      (gramNodeWeight 28 26 : ℤ) * pairsWide 650 oddTabLitP28N26 +
      (gramNodeWeight 28 27 : ℤ) * pairsWide 650 oddTabLitP28N27 +
      (gramNodeWeight 28 28 : ℤ) * pairsWide 650 oddTabLitP28N28 +
      (gramNodeWeight 28 29 : ℤ) * pairsWide 650 oddTabLitP28N29 +
      (gramNodeWeight 28 30 : ℤ) * pairsWide 650 oddTabLitP28N30 +
      (gramNodeWeight 28 31 : ℤ) * pairsWide 650 oddTabLitP28N31 +
      zBias 256 650))

/-- The panel `28` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP28 : (oddTabPanelLitP28 : ℤ) = oddTabPanelSum 28 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP28N0, oddTabP28N1, oddTabP28N2, oddTabP28N3,
    oddTabP28N4, oddTabP28N5, oddTabP28N6, oddTabP28N7,
    oddTabP28N8, oddTabP28N9, oddTabP28N10, oddTabP28N11,
    oddTabP28N12, oddTabP28N13, oddTabP28N14, oddTabP28N15,
    oddTabP28N16, oddTabP28N17, oddTabP28N18, oddTabP28N19,
    oddTabP28N20, oddTabP28N21, oddTabP28N22, oddTabP28N23,
    oddTabP28N24, oddTabP28N25, oddTabP28N26, oddTabP28N27,
    oddTabP28N28, oddTabP28N29, oddTabP28N30, oddTabP28N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
