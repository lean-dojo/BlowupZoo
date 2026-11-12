/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P37G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P37G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P37G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P37G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P37G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P37G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P37G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P37G3

/-!
# The odd table kernel on panel `37`

The flags of the `32` nodes of panel `37` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `37`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP37 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 37 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP37N0, oddTabFlagP37N1, oddTabFlagP37N2, oddTabFlagP37N3,
    oddTabFlagP37N4, oddTabFlagP37N5, oddTabFlagP37N6, oddTabFlagP37N7,
    oddTabFlagP37N8, oddTabFlagP37N9, oddTabFlagP37N10, oddTabFlagP37N11,
    oddTabFlagP37N12, oddTabFlagP37N13, oddTabFlagP37N14, oddTabFlagP37N15,
    oddTabFlagP37N16, oddTabFlagP37N17, oddTabFlagP37N18, oddTabFlagP37N19,
    oddTabFlagP37N20, oddTabFlagP37N21, oddTabFlagP37N22, oddTabFlagP37N23,
    oddTabFlagP37N24, oddTabFlagP37N25, oddTabFlagP37N26, oddTabFlagP37N27,
    oddTabFlagP37N28, oddTabFlagP37N29, oddTabFlagP37N30, oddTabFlagP37N31]

/-- The pair rows of the `32` nodes of panel `37` with the node weights, plus the bias. -/
def oddTabPanelLitP37 : ℕ := precomputed% 20800 0xe195484d3b7e2f06
  computed_nat% (Int.toNat (
      (gramNodeWeight 37 0 : ℤ) * pairsWide 650 oddTabLitP37N0 +
      (gramNodeWeight 37 1 : ℤ) * pairsWide 650 oddTabLitP37N1 +
      (gramNodeWeight 37 2 : ℤ) * pairsWide 650 oddTabLitP37N2 +
      (gramNodeWeight 37 3 : ℤ) * pairsWide 650 oddTabLitP37N3 +
      (gramNodeWeight 37 4 : ℤ) * pairsWide 650 oddTabLitP37N4 +
      (gramNodeWeight 37 5 : ℤ) * pairsWide 650 oddTabLitP37N5 +
      (gramNodeWeight 37 6 : ℤ) * pairsWide 650 oddTabLitP37N6 +
      (gramNodeWeight 37 7 : ℤ) * pairsWide 650 oddTabLitP37N7 +
      (gramNodeWeight 37 8 : ℤ) * pairsWide 650 oddTabLitP37N8 +
      (gramNodeWeight 37 9 : ℤ) * pairsWide 650 oddTabLitP37N9 +
      (gramNodeWeight 37 10 : ℤ) * pairsWide 650 oddTabLitP37N10 +
      (gramNodeWeight 37 11 : ℤ) * pairsWide 650 oddTabLitP37N11 +
      (gramNodeWeight 37 12 : ℤ) * pairsWide 650 oddTabLitP37N12 +
      (gramNodeWeight 37 13 : ℤ) * pairsWide 650 oddTabLitP37N13 +
      (gramNodeWeight 37 14 : ℤ) * pairsWide 650 oddTabLitP37N14 +
      (gramNodeWeight 37 15 : ℤ) * pairsWide 650 oddTabLitP37N15 +
      (gramNodeWeight 37 16 : ℤ) * pairsWide 650 oddTabLitP37N16 +
      (gramNodeWeight 37 17 : ℤ) * pairsWide 650 oddTabLitP37N17 +
      (gramNodeWeight 37 18 : ℤ) * pairsWide 650 oddTabLitP37N18 +
      (gramNodeWeight 37 19 : ℤ) * pairsWide 650 oddTabLitP37N19 +
      (gramNodeWeight 37 20 : ℤ) * pairsWide 650 oddTabLitP37N20 +
      (gramNodeWeight 37 21 : ℤ) * pairsWide 650 oddTabLitP37N21 +
      (gramNodeWeight 37 22 : ℤ) * pairsWide 650 oddTabLitP37N22 +
      (gramNodeWeight 37 23 : ℤ) * pairsWide 650 oddTabLitP37N23 +
      (gramNodeWeight 37 24 : ℤ) * pairsWide 650 oddTabLitP37N24 +
      (gramNodeWeight 37 25 : ℤ) * pairsWide 650 oddTabLitP37N25 +
      (gramNodeWeight 37 26 : ℤ) * pairsWide 650 oddTabLitP37N26 +
      (gramNodeWeight 37 27 : ℤ) * pairsWide 650 oddTabLitP37N27 +
      (gramNodeWeight 37 28 : ℤ) * pairsWide 650 oddTabLitP37N28 +
      (gramNodeWeight 37 29 : ℤ) * pairsWide 650 oddTabLitP37N29 +
      (gramNodeWeight 37 30 : ℤ) * pairsWide 650 oddTabLitP37N30 +
      (gramNodeWeight 37 31 : ℤ) * pairsWide 650 oddTabLitP37N31 +
      zBias 256 650))

/-- The panel `37` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP37 : (oddTabPanelLitP37 : ℤ) = oddTabPanelSum 37 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP37N0, oddTabP37N1, oddTabP37N2, oddTabP37N3,
    oddTabP37N4, oddTabP37N5, oddTabP37N6, oddTabP37N7,
    oddTabP37N8, oddTabP37N9, oddTabP37N10, oddTabP37N11,
    oddTabP37N12, oddTabP37N13, oddTabP37N14, oddTabP37N15,
    oddTabP37N16, oddTabP37N17, oddTabP37N18, oddTabP37N19,
    oddTabP37N20, oddTabP37N21, oddTabP37N22, oddTabP37N23,
    oddTabP37N24, oddTabP37N25, oddTabP37N26, oddTabP37N27,
    oddTabP37N28, oddTabP37N29, oddTabP37N30, oddTabP37N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
