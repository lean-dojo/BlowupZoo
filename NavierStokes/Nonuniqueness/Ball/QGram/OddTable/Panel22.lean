/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P22G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P22G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P22G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P22G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P22G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P22G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P22G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P22G3

/-!
# The odd table kernel on panel `22`

The flags of the `32` nodes of panel `22` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `22`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP22 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 22 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP22N0, oddTabFlagP22N1, oddTabFlagP22N2, oddTabFlagP22N3,
    oddTabFlagP22N4, oddTabFlagP22N5, oddTabFlagP22N6, oddTabFlagP22N7,
    oddTabFlagP22N8, oddTabFlagP22N9, oddTabFlagP22N10, oddTabFlagP22N11,
    oddTabFlagP22N12, oddTabFlagP22N13, oddTabFlagP22N14, oddTabFlagP22N15,
    oddTabFlagP22N16, oddTabFlagP22N17, oddTabFlagP22N18, oddTabFlagP22N19,
    oddTabFlagP22N20, oddTabFlagP22N21, oddTabFlagP22N22, oddTabFlagP22N23,
    oddTabFlagP22N24, oddTabFlagP22N25, oddTabFlagP22N26, oddTabFlagP22N27,
    oddTabFlagP22N28, oddTabFlagP22N29, oddTabFlagP22N30, oddTabFlagP22N31]

/-- The pair rows of the `32` nodes of panel `22` with the node weights, plus the bias. -/
def oddTabPanelLitP22 : ℕ := precomputed% 20800 0x0ec1da2f9260142a
  computed_nat% (Int.toNat (
      (gramNodeWeight 22 0 : ℤ) * pairsWide 650 oddTabLitP22N0 +
      (gramNodeWeight 22 1 : ℤ) * pairsWide 650 oddTabLitP22N1 +
      (gramNodeWeight 22 2 : ℤ) * pairsWide 650 oddTabLitP22N2 +
      (gramNodeWeight 22 3 : ℤ) * pairsWide 650 oddTabLitP22N3 +
      (gramNodeWeight 22 4 : ℤ) * pairsWide 650 oddTabLitP22N4 +
      (gramNodeWeight 22 5 : ℤ) * pairsWide 650 oddTabLitP22N5 +
      (gramNodeWeight 22 6 : ℤ) * pairsWide 650 oddTabLitP22N6 +
      (gramNodeWeight 22 7 : ℤ) * pairsWide 650 oddTabLitP22N7 +
      (gramNodeWeight 22 8 : ℤ) * pairsWide 650 oddTabLitP22N8 +
      (gramNodeWeight 22 9 : ℤ) * pairsWide 650 oddTabLitP22N9 +
      (gramNodeWeight 22 10 : ℤ) * pairsWide 650 oddTabLitP22N10 +
      (gramNodeWeight 22 11 : ℤ) * pairsWide 650 oddTabLitP22N11 +
      (gramNodeWeight 22 12 : ℤ) * pairsWide 650 oddTabLitP22N12 +
      (gramNodeWeight 22 13 : ℤ) * pairsWide 650 oddTabLitP22N13 +
      (gramNodeWeight 22 14 : ℤ) * pairsWide 650 oddTabLitP22N14 +
      (gramNodeWeight 22 15 : ℤ) * pairsWide 650 oddTabLitP22N15 +
      (gramNodeWeight 22 16 : ℤ) * pairsWide 650 oddTabLitP22N16 +
      (gramNodeWeight 22 17 : ℤ) * pairsWide 650 oddTabLitP22N17 +
      (gramNodeWeight 22 18 : ℤ) * pairsWide 650 oddTabLitP22N18 +
      (gramNodeWeight 22 19 : ℤ) * pairsWide 650 oddTabLitP22N19 +
      (gramNodeWeight 22 20 : ℤ) * pairsWide 650 oddTabLitP22N20 +
      (gramNodeWeight 22 21 : ℤ) * pairsWide 650 oddTabLitP22N21 +
      (gramNodeWeight 22 22 : ℤ) * pairsWide 650 oddTabLitP22N22 +
      (gramNodeWeight 22 23 : ℤ) * pairsWide 650 oddTabLitP22N23 +
      (gramNodeWeight 22 24 : ℤ) * pairsWide 650 oddTabLitP22N24 +
      (gramNodeWeight 22 25 : ℤ) * pairsWide 650 oddTabLitP22N25 +
      (gramNodeWeight 22 26 : ℤ) * pairsWide 650 oddTabLitP22N26 +
      (gramNodeWeight 22 27 : ℤ) * pairsWide 650 oddTabLitP22N27 +
      (gramNodeWeight 22 28 : ℤ) * pairsWide 650 oddTabLitP22N28 +
      (gramNodeWeight 22 29 : ℤ) * pairsWide 650 oddTabLitP22N29 +
      (gramNodeWeight 22 30 : ℤ) * pairsWide 650 oddTabLitP22N30 +
      (gramNodeWeight 22 31 : ℤ) * pairsWide 650 oddTabLitP22N31 +
      zBias 256 650))

/-- The panel `22` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP22 : (oddTabPanelLitP22 : ℤ) = oddTabPanelSum 22 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP22N0, oddTabP22N1, oddTabP22N2, oddTabP22N3,
    oddTabP22N4, oddTabP22N5, oddTabP22N6, oddTabP22N7,
    oddTabP22N8, oddTabP22N9, oddTabP22N10, oddTabP22N11,
    oddTabP22N12, oddTabP22N13, oddTabP22N14, oddTabP22N15,
    oddTabP22N16, oddTabP22N17, oddTabP22N18, oddTabP22N19,
    oddTabP22N20, oddTabP22N21, oddTabP22N22, oddTabP22N23,
    oddTabP22N24, oddTabP22N25, oddTabP22N26, oddTabP22N27,
    oddTabP22N28, oddTabP22N29, oddTabP22N30, oddTabP22N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
