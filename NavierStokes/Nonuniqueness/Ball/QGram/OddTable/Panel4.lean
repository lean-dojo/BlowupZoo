/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P4G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P4G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P4G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P4G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P4G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P4G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P4G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P4G3

/-!
# The odd table kernel on panel `4`

The flags of the `32` nodes of panel `4` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `4`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP4 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 4 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP4N0, oddTabFlagP4N1, oddTabFlagP4N2, oddTabFlagP4N3,
    oddTabFlagP4N4, oddTabFlagP4N5, oddTabFlagP4N6, oddTabFlagP4N7,
    oddTabFlagP4N8, oddTabFlagP4N9, oddTabFlagP4N10, oddTabFlagP4N11,
    oddTabFlagP4N12, oddTabFlagP4N13, oddTabFlagP4N14, oddTabFlagP4N15,
    oddTabFlagP4N16, oddTabFlagP4N17, oddTabFlagP4N18, oddTabFlagP4N19,
    oddTabFlagP4N20, oddTabFlagP4N21, oddTabFlagP4N22, oddTabFlagP4N23,
    oddTabFlagP4N24, oddTabFlagP4N25, oddTabFlagP4N26, oddTabFlagP4N27,
    oddTabFlagP4N28, oddTabFlagP4N29, oddTabFlagP4N30, oddTabFlagP4N31]

/-- The pair rows of the `32` nodes of panel `4` with the node weights, plus the bias. -/
def oddTabPanelLitP4 : ℕ := precomputed% 20800 0x7b337be0e6a959c4
  computed_nat% (Int.toNat (
      (gramNodeWeight 4 0 : ℤ) * pairsWide 650 oddTabLitP4N0 +
      (gramNodeWeight 4 1 : ℤ) * pairsWide 650 oddTabLitP4N1 +
      (gramNodeWeight 4 2 : ℤ) * pairsWide 650 oddTabLitP4N2 +
      (gramNodeWeight 4 3 : ℤ) * pairsWide 650 oddTabLitP4N3 +
      (gramNodeWeight 4 4 : ℤ) * pairsWide 650 oddTabLitP4N4 +
      (gramNodeWeight 4 5 : ℤ) * pairsWide 650 oddTabLitP4N5 +
      (gramNodeWeight 4 6 : ℤ) * pairsWide 650 oddTabLitP4N6 +
      (gramNodeWeight 4 7 : ℤ) * pairsWide 650 oddTabLitP4N7 +
      (gramNodeWeight 4 8 : ℤ) * pairsWide 650 oddTabLitP4N8 +
      (gramNodeWeight 4 9 : ℤ) * pairsWide 650 oddTabLitP4N9 +
      (gramNodeWeight 4 10 : ℤ) * pairsWide 650 oddTabLitP4N10 +
      (gramNodeWeight 4 11 : ℤ) * pairsWide 650 oddTabLitP4N11 +
      (gramNodeWeight 4 12 : ℤ) * pairsWide 650 oddTabLitP4N12 +
      (gramNodeWeight 4 13 : ℤ) * pairsWide 650 oddTabLitP4N13 +
      (gramNodeWeight 4 14 : ℤ) * pairsWide 650 oddTabLitP4N14 +
      (gramNodeWeight 4 15 : ℤ) * pairsWide 650 oddTabLitP4N15 +
      (gramNodeWeight 4 16 : ℤ) * pairsWide 650 oddTabLitP4N16 +
      (gramNodeWeight 4 17 : ℤ) * pairsWide 650 oddTabLitP4N17 +
      (gramNodeWeight 4 18 : ℤ) * pairsWide 650 oddTabLitP4N18 +
      (gramNodeWeight 4 19 : ℤ) * pairsWide 650 oddTabLitP4N19 +
      (gramNodeWeight 4 20 : ℤ) * pairsWide 650 oddTabLitP4N20 +
      (gramNodeWeight 4 21 : ℤ) * pairsWide 650 oddTabLitP4N21 +
      (gramNodeWeight 4 22 : ℤ) * pairsWide 650 oddTabLitP4N22 +
      (gramNodeWeight 4 23 : ℤ) * pairsWide 650 oddTabLitP4N23 +
      (gramNodeWeight 4 24 : ℤ) * pairsWide 650 oddTabLitP4N24 +
      (gramNodeWeight 4 25 : ℤ) * pairsWide 650 oddTabLitP4N25 +
      (gramNodeWeight 4 26 : ℤ) * pairsWide 650 oddTabLitP4N26 +
      (gramNodeWeight 4 27 : ℤ) * pairsWide 650 oddTabLitP4N27 +
      (gramNodeWeight 4 28 : ℤ) * pairsWide 650 oddTabLitP4N28 +
      (gramNodeWeight 4 29 : ℤ) * pairsWide 650 oddTabLitP4N29 +
      (gramNodeWeight 4 30 : ℤ) * pairsWide 650 oddTabLitP4N30 +
      (gramNodeWeight 4 31 : ℤ) * pairsWide 650 oddTabLitP4N31 +
      zBias 256 650))

/-- The panel `4` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP4 : (oddTabPanelLitP4 : ℤ) = oddTabPanelSum 4 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP4N0, oddTabP4N1, oddTabP4N2, oddTabP4N3,
    oddTabP4N4, oddTabP4N5, oddTabP4N6, oddTabP4N7,
    oddTabP4N8, oddTabP4N9, oddTabP4N10, oddTabP4N11,
    oddTabP4N12, oddTabP4N13, oddTabP4N14, oddTabP4N15,
    oddTabP4N16, oddTabP4N17, oddTabP4N18, oddTabP4N19,
    oddTabP4N20, oddTabP4N21, oddTabP4N22, oddTabP4N23,
    oddTabP4N24, oddTabP4N25, oddTabP4N26, oddTabP4N27,
    oddTabP4N28, oddTabP4N29, oddTabP4N30, oddTabP4N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
