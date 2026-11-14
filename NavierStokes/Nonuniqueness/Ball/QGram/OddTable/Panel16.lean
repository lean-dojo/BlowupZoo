/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P16G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P16G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P16G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P16G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P16G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P16G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P16G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P16G3

/-!
# The odd table kernel on panel `16`

The flags of the `32` nodes of panel `16` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `16`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP16 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 16 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP16N0, oddTabFlagP16N1, oddTabFlagP16N2, oddTabFlagP16N3,
    oddTabFlagP16N4, oddTabFlagP16N5, oddTabFlagP16N6, oddTabFlagP16N7,
    oddTabFlagP16N8, oddTabFlagP16N9, oddTabFlagP16N10, oddTabFlagP16N11,
    oddTabFlagP16N12, oddTabFlagP16N13, oddTabFlagP16N14, oddTabFlagP16N15,
    oddTabFlagP16N16, oddTabFlagP16N17, oddTabFlagP16N18, oddTabFlagP16N19,
    oddTabFlagP16N20, oddTabFlagP16N21, oddTabFlagP16N22, oddTabFlagP16N23,
    oddTabFlagP16N24, oddTabFlagP16N25, oddTabFlagP16N26, oddTabFlagP16N27,
    oddTabFlagP16N28, oddTabFlagP16N29, oddTabFlagP16N30, oddTabFlagP16N31]

/-- The pair rows of the `32` nodes of panel `16` with the node weights, plus the bias. -/
def oddTabPanelLitP16 : ℕ := precomputed% 20800 0xe10a3df6fb752466
  computed_nat% (Int.toNat (
      (gramNodeWeight 16 0 : ℤ) * pairsWide 650 oddTabLitP16N0 +
      (gramNodeWeight 16 1 : ℤ) * pairsWide 650 oddTabLitP16N1 +
      (gramNodeWeight 16 2 : ℤ) * pairsWide 650 oddTabLitP16N2 +
      (gramNodeWeight 16 3 : ℤ) * pairsWide 650 oddTabLitP16N3 +
      (gramNodeWeight 16 4 : ℤ) * pairsWide 650 oddTabLitP16N4 +
      (gramNodeWeight 16 5 : ℤ) * pairsWide 650 oddTabLitP16N5 +
      (gramNodeWeight 16 6 : ℤ) * pairsWide 650 oddTabLitP16N6 +
      (gramNodeWeight 16 7 : ℤ) * pairsWide 650 oddTabLitP16N7 +
      (gramNodeWeight 16 8 : ℤ) * pairsWide 650 oddTabLitP16N8 +
      (gramNodeWeight 16 9 : ℤ) * pairsWide 650 oddTabLitP16N9 +
      (gramNodeWeight 16 10 : ℤ) * pairsWide 650 oddTabLitP16N10 +
      (gramNodeWeight 16 11 : ℤ) * pairsWide 650 oddTabLitP16N11 +
      (gramNodeWeight 16 12 : ℤ) * pairsWide 650 oddTabLitP16N12 +
      (gramNodeWeight 16 13 : ℤ) * pairsWide 650 oddTabLitP16N13 +
      (gramNodeWeight 16 14 : ℤ) * pairsWide 650 oddTabLitP16N14 +
      (gramNodeWeight 16 15 : ℤ) * pairsWide 650 oddTabLitP16N15 +
      (gramNodeWeight 16 16 : ℤ) * pairsWide 650 oddTabLitP16N16 +
      (gramNodeWeight 16 17 : ℤ) * pairsWide 650 oddTabLitP16N17 +
      (gramNodeWeight 16 18 : ℤ) * pairsWide 650 oddTabLitP16N18 +
      (gramNodeWeight 16 19 : ℤ) * pairsWide 650 oddTabLitP16N19 +
      (gramNodeWeight 16 20 : ℤ) * pairsWide 650 oddTabLitP16N20 +
      (gramNodeWeight 16 21 : ℤ) * pairsWide 650 oddTabLitP16N21 +
      (gramNodeWeight 16 22 : ℤ) * pairsWide 650 oddTabLitP16N22 +
      (gramNodeWeight 16 23 : ℤ) * pairsWide 650 oddTabLitP16N23 +
      (gramNodeWeight 16 24 : ℤ) * pairsWide 650 oddTabLitP16N24 +
      (gramNodeWeight 16 25 : ℤ) * pairsWide 650 oddTabLitP16N25 +
      (gramNodeWeight 16 26 : ℤ) * pairsWide 650 oddTabLitP16N26 +
      (gramNodeWeight 16 27 : ℤ) * pairsWide 650 oddTabLitP16N27 +
      (gramNodeWeight 16 28 : ℤ) * pairsWide 650 oddTabLitP16N28 +
      (gramNodeWeight 16 29 : ℤ) * pairsWide 650 oddTabLitP16N29 +
      (gramNodeWeight 16 30 : ℤ) * pairsWide 650 oddTabLitP16N30 +
      (gramNodeWeight 16 31 : ℤ) * pairsWide 650 oddTabLitP16N31 +
      zBias 256 650))

/-- The panel `16` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP16 : (oddTabPanelLitP16 : ℤ) = oddTabPanelSum 16 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP16N0, oddTabP16N1, oddTabP16N2, oddTabP16N3,
    oddTabP16N4, oddTabP16N5, oddTabP16N6, oddTabP16N7,
    oddTabP16N8, oddTabP16N9, oddTabP16N10, oddTabP16N11,
    oddTabP16N12, oddTabP16N13, oddTabP16N14, oddTabP16N15,
    oddTabP16N16, oddTabP16N17, oddTabP16N18, oddTabP16N19,
    oddTabP16N20, oddTabP16N21, oddTabP16N22, oddTabP16N23,
    oddTabP16N24, oddTabP16N25, oddTabP16N26, oddTabP16N27,
    oddTabP16N28, oddTabP16N29, oddTabP16N30, oddTabP16N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
