/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P38G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P38G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P38G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P38G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P38G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P38G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P38G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P38G3

/-!
# The odd table kernel on panel `38`

The flags of the `32` nodes of panel `38` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `38`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP38 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 38 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP38N0, oddTabFlagP38N1, oddTabFlagP38N2, oddTabFlagP38N3,
    oddTabFlagP38N4, oddTabFlagP38N5, oddTabFlagP38N6, oddTabFlagP38N7,
    oddTabFlagP38N8, oddTabFlagP38N9, oddTabFlagP38N10, oddTabFlagP38N11,
    oddTabFlagP38N12, oddTabFlagP38N13, oddTabFlagP38N14, oddTabFlagP38N15,
    oddTabFlagP38N16, oddTabFlagP38N17, oddTabFlagP38N18, oddTabFlagP38N19,
    oddTabFlagP38N20, oddTabFlagP38N21, oddTabFlagP38N22, oddTabFlagP38N23,
    oddTabFlagP38N24, oddTabFlagP38N25, oddTabFlagP38N26, oddTabFlagP38N27,
    oddTabFlagP38N28, oddTabFlagP38N29, oddTabFlagP38N30, oddTabFlagP38N31]

/-- The pair rows of the `32` nodes of panel `38` with the node weights, plus the bias. -/
def oddTabPanelLitP38 : ℕ := precomputed% 20800 0xa5aae76ea632c9b3
  computed_nat% (Int.toNat (
      (gramNodeWeight 38 0 : ℤ) * pairsWide 650 oddTabLitP38N0 +
      (gramNodeWeight 38 1 : ℤ) * pairsWide 650 oddTabLitP38N1 +
      (gramNodeWeight 38 2 : ℤ) * pairsWide 650 oddTabLitP38N2 +
      (gramNodeWeight 38 3 : ℤ) * pairsWide 650 oddTabLitP38N3 +
      (gramNodeWeight 38 4 : ℤ) * pairsWide 650 oddTabLitP38N4 +
      (gramNodeWeight 38 5 : ℤ) * pairsWide 650 oddTabLitP38N5 +
      (gramNodeWeight 38 6 : ℤ) * pairsWide 650 oddTabLitP38N6 +
      (gramNodeWeight 38 7 : ℤ) * pairsWide 650 oddTabLitP38N7 +
      (gramNodeWeight 38 8 : ℤ) * pairsWide 650 oddTabLitP38N8 +
      (gramNodeWeight 38 9 : ℤ) * pairsWide 650 oddTabLitP38N9 +
      (gramNodeWeight 38 10 : ℤ) * pairsWide 650 oddTabLitP38N10 +
      (gramNodeWeight 38 11 : ℤ) * pairsWide 650 oddTabLitP38N11 +
      (gramNodeWeight 38 12 : ℤ) * pairsWide 650 oddTabLitP38N12 +
      (gramNodeWeight 38 13 : ℤ) * pairsWide 650 oddTabLitP38N13 +
      (gramNodeWeight 38 14 : ℤ) * pairsWide 650 oddTabLitP38N14 +
      (gramNodeWeight 38 15 : ℤ) * pairsWide 650 oddTabLitP38N15 +
      (gramNodeWeight 38 16 : ℤ) * pairsWide 650 oddTabLitP38N16 +
      (gramNodeWeight 38 17 : ℤ) * pairsWide 650 oddTabLitP38N17 +
      (gramNodeWeight 38 18 : ℤ) * pairsWide 650 oddTabLitP38N18 +
      (gramNodeWeight 38 19 : ℤ) * pairsWide 650 oddTabLitP38N19 +
      (gramNodeWeight 38 20 : ℤ) * pairsWide 650 oddTabLitP38N20 +
      (gramNodeWeight 38 21 : ℤ) * pairsWide 650 oddTabLitP38N21 +
      (gramNodeWeight 38 22 : ℤ) * pairsWide 650 oddTabLitP38N22 +
      (gramNodeWeight 38 23 : ℤ) * pairsWide 650 oddTabLitP38N23 +
      (gramNodeWeight 38 24 : ℤ) * pairsWide 650 oddTabLitP38N24 +
      (gramNodeWeight 38 25 : ℤ) * pairsWide 650 oddTabLitP38N25 +
      (gramNodeWeight 38 26 : ℤ) * pairsWide 650 oddTabLitP38N26 +
      (gramNodeWeight 38 27 : ℤ) * pairsWide 650 oddTabLitP38N27 +
      (gramNodeWeight 38 28 : ℤ) * pairsWide 650 oddTabLitP38N28 +
      (gramNodeWeight 38 29 : ℤ) * pairsWide 650 oddTabLitP38N29 +
      (gramNodeWeight 38 30 : ℤ) * pairsWide 650 oddTabLitP38N30 +
      (gramNodeWeight 38 31 : ℤ) * pairsWide 650 oddTabLitP38N31 +
      zBias 256 650))

/-- The panel `38` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP38 : (oddTabPanelLitP38 : ℤ) = oddTabPanelSum 38 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP38N0, oddTabP38N1, oddTabP38N2, oddTabP38N3,
    oddTabP38N4, oddTabP38N5, oddTabP38N6, oddTabP38N7,
    oddTabP38N8, oddTabP38N9, oddTabP38N10, oddTabP38N11,
    oddTabP38N12, oddTabP38N13, oddTabP38N14, oddTabP38N15,
    oddTabP38N16, oddTabP38N17, oddTabP38N18, oddTabP38N19,
    oddTabP38N20, oddTabP38N21, oddTabP38N22, oddTabP38N23,
    oddTabP38N24, oddTabP38N25, oddTabP38N26, oddTabP38N27,
    oddTabP38N28, oddTabP38N29, oddTabP38N30, oddTabP38N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
