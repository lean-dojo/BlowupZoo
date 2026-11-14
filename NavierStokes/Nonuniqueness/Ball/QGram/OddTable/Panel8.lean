/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P8G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P8G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P8G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P8G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P8G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P8G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P8G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P8G3

/-!
# The odd table kernel on panel `8`

The flags of the `32` nodes of panel `8` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `8`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP8 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 8 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP8N0, oddTabFlagP8N1, oddTabFlagP8N2, oddTabFlagP8N3,
    oddTabFlagP8N4, oddTabFlagP8N5, oddTabFlagP8N6, oddTabFlagP8N7,
    oddTabFlagP8N8, oddTabFlagP8N9, oddTabFlagP8N10, oddTabFlagP8N11,
    oddTabFlagP8N12, oddTabFlagP8N13, oddTabFlagP8N14, oddTabFlagP8N15,
    oddTabFlagP8N16, oddTabFlagP8N17, oddTabFlagP8N18, oddTabFlagP8N19,
    oddTabFlagP8N20, oddTabFlagP8N21, oddTabFlagP8N22, oddTabFlagP8N23,
    oddTabFlagP8N24, oddTabFlagP8N25, oddTabFlagP8N26, oddTabFlagP8N27,
    oddTabFlagP8N28, oddTabFlagP8N29, oddTabFlagP8N30, oddTabFlagP8N31]

/-- The pair rows of the `32` nodes of panel `8` with the node weights, plus the bias. -/
def oddTabPanelLitP8 : ℕ := precomputed% 20800 0x26f60b459c53ea71
  computed_nat% (Int.toNat (
      (gramNodeWeight 8 0 : ℤ) * pairsWide 650 oddTabLitP8N0 +
      (gramNodeWeight 8 1 : ℤ) * pairsWide 650 oddTabLitP8N1 +
      (gramNodeWeight 8 2 : ℤ) * pairsWide 650 oddTabLitP8N2 +
      (gramNodeWeight 8 3 : ℤ) * pairsWide 650 oddTabLitP8N3 +
      (gramNodeWeight 8 4 : ℤ) * pairsWide 650 oddTabLitP8N4 +
      (gramNodeWeight 8 5 : ℤ) * pairsWide 650 oddTabLitP8N5 +
      (gramNodeWeight 8 6 : ℤ) * pairsWide 650 oddTabLitP8N6 +
      (gramNodeWeight 8 7 : ℤ) * pairsWide 650 oddTabLitP8N7 +
      (gramNodeWeight 8 8 : ℤ) * pairsWide 650 oddTabLitP8N8 +
      (gramNodeWeight 8 9 : ℤ) * pairsWide 650 oddTabLitP8N9 +
      (gramNodeWeight 8 10 : ℤ) * pairsWide 650 oddTabLitP8N10 +
      (gramNodeWeight 8 11 : ℤ) * pairsWide 650 oddTabLitP8N11 +
      (gramNodeWeight 8 12 : ℤ) * pairsWide 650 oddTabLitP8N12 +
      (gramNodeWeight 8 13 : ℤ) * pairsWide 650 oddTabLitP8N13 +
      (gramNodeWeight 8 14 : ℤ) * pairsWide 650 oddTabLitP8N14 +
      (gramNodeWeight 8 15 : ℤ) * pairsWide 650 oddTabLitP8N15 +
      (gramNodeWeight 8 16 : ℤ) * pairsWide 650 oddTabLitP8N16 +
      (gramNodeWeight 8 17 : ℤ) * pairsWide 650 oddTabLitP8N17 +
      (gramNodeWeight 8 18 : ℤ) * pairsWide 650 oddTabLitP8N18 +
      (gramNodeWeight 8 19 : ℤ) * pairsWide 650 oddTabLitP8N19 +
      (gramNodeWeight 8 20 : ℤ) * pairsWide 650 oddTabLitP8N20 +
      (gramNodeWeight 8 21 : ℤ) * pairsWide 650 oddTabLitP8N21 +
      (gramNodeWeight 8 22 : ℤ) * pairsWide 650 oddTabLitP8N22 +
      (gramNodeWeight 8 23 : ℤ) * pairsWide 650 oddTabLitP8N23 +
      (gramNodeWeight 8 24 : ℤ) * pairsWide 650 oddTabLitP8N24 +
      (gramNodeWeight 8 25 : ℤ) * pairsWide 650 oddTabLitP8N25 +
      (gramNodeWeight 8 26 : ℤ) * pairsWide 650 oddTabLitP8N26 +
      (gramNodeWeight 8 27 : ℤ) * pairsWide 650 oddTabLitP8N27 +
      (gramNodeWeight 8 28 : ℤ) * pairsWide 650 oddTabLitP8N28 +
      (gramNodeWeight 8 29 : ℤ) * pairsWide 650 oddTabLitP8N29 +
      (gramNodeWeight 8 30 : ℤ) * pairsWide 650 oddTabLitP8N30 +
      (gramNodeWeight 8 31 : ℤ) * pairsWide 650 oddTabLitP8N31 +
      zBias 256 650))

/-- The panel `8` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP8 : (oddTabPanelLitP8 : ℤ) = oddTabPanelSum 8 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP8N0, oddTabP8N1, oddTabP8N2, oddTabP8N3,
    oddTabP8N4, oddTabP8N5, oddTabP8N6, oddTabP8N7,
    oddTabP8N8, oddTabP8N9, oddTabP8N10, oddTabP8N11,
    oddTabP8N12, oddTabP8N13, oddTabP8N14, oddTabP8N15,
    oddTabP8N16, oddTabP8N17, oddTabP8N18, oddTabP8N19,
    oddTabP8N20, oddTabP8N21, oddTabP8N22, oddTabP8N23,
    oddTabP8N24, oddTabP8N25, oddTabP8N26, oddTabP8N27,
    oddTabP8N28, oddTabP8N29, oddTabP8N30, oddTabP8N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
