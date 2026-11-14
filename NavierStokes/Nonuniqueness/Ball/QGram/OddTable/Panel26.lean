/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P26G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P26G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P26G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P26G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P26G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P26G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P26G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P26G3

/-!
# The odd table kernel on panel `26`

The flags of the `32` nodes of panel `26` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `26`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP26 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 26 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP26N0, oddTabFlagP26N1, oddTabFlagP26N2, oddTabFlagP26N3,
    oddTabFlagP26N4, oddTabFlagP26N5, oddTabFlagP26N6, oddTabFlagP26N7,
    oddTabFlagP26N8, oddTabFlagP26N9, oddTabFlagP26N10, oddTabFlagP26N11,
    oddTabFlagP26N12, oddTabFlagP26N13, oddTabFlagP26N14, oddTabFlagP26N15,
    oddTabFlagP26N16, oddTabFlagP26N17, oddTabFlagP26N18, oddTabFlagP26N19,
    oddTabFlagP26N20, oddTabFlagP26N21, oddTabFlagP26N22, oddTabFlagP26N23,
    oddTabFlagP26N24, oddTabFlagP26N25, oddTabFlagP26N26, oddTabFlagP26N27,
    oddTabFlagP26N28, oddTabFlagP26N29, oddTabFlagP26N30, oddTabFlagP26N31]

/-- The pair rows of the `32` nodes of panel `26` with the node weights, plus the bias. -/
def oddTabPanelLitP26 : ℕ := precomputed% 20800 0x9d150db2cc3ce785
  computed_nat% (Int.toNat (
      (gramNodeWeight 26 0 : ℤ) * pairsWide 650 oddTabLitP26N0 +
      (gramNodeWeight 26 1 : ℤ) * pairsWide 650 oddTabLitP26N1 +
      (gramNodeWeight 26 2 : ℤ) * pairsWide 650 oddTabLitP26N2 +
      (gramNodeWeight 26 3 : ℤ) * pairsWide 650 oddTabLitP26N3 +
      (gramNodeWeight 26 4 : ℤ) * pairsWide 650 oddTabLitP26N4 +
      (gramNodeWeight 26 5 : ℤ) * pairsWide 650 oddTabLitP26N5 +
      (gramNodeWeight 26 6 : ℤ) * pairsWide 650 oddTabLitP26N6 +
      (gramNodeWeight 26 7 : ℤ) * pairsWide 650 oddTabLitP26N7 +
      (gramNodeWeight 26 8 : ℤ) * pairsWide 650 oddTabLitP26N8 +
      (gramNodeWeight 26 9 : ℤ) * pairsWide 650 oddTabLitP26N9 +
      (gramNodeWeight 26 10 : ℤ) * pairsWide 650 oddTabLitP26N10 +
      (gramNodeWeight 26 11 : ℤ) * pairsWide 650 oddTabLitP26N11 +
      (gramNodeWeight 26 12 : ℤ) * pairsWide 650 oddTabLitP26N12 +
      (gramNodeWeight 26 13 : ℤ) * pairsWide 650 oddTabLitP26N13 +
      (gramNodeWeight 26 14 : ℤ) * pairsWide 650 oddTabLitP26N14 +
      (gramNodeWeight 26 15 : ℤ) * pairsWide 650 oddTabLitP26N15 +
      (gramNodeWeight 26 16 : ℤ) * pairsWide 650 oddTabLitP26N16 +
      (gramNodeWeight 26 17 : ℤ) * pairsWide 650 oddTabLitP26N17 +
      (gramNodeWeight 26 18 : ℤ) * pairsWide 650 oddTabLitP26N18 +
      (gramNodeWeight 26 19 : ℤ) * pairsWide 650 oddTabLitP26N19 +
      (gramNodeWeight 26 20 : ℤ) * pairsWide 650 oddTabLitP26N20 +
      (gramNodeWeight 26 21 : ℤ) * pairsWide 650 oddTabLitP26N21 +
      (gramNodeWeight 26 22 : ℤ) * pairsWide 650 oddTabLitP26N22 +
      (gramNodeWeight 26 23 : ℤ) * pairsWide 650 oddTabLitP26N23 +
      (gramNodeWeight 26 24 : ℤ) * pairsWide 650 oddTabLitP26N24 +
      (gramNodeWeight 26 25 : ℤ) * pairsWide 650 oddTabLitP26N25 +
      (gramNodeWeight 26 26 : ℤ) * pairsWide 650 oddTabLitP26N26 +
      (gramNodeWeight 26 27 : ℤ) * pairsWide 650 oddTabLitP26N27 +
      (gramNodeWeight 26 28 : ℤ) * pairsWide 650 oddTabLitP26N28 +
      (gramNodeWeight 26 29 : ℤ) * pairsWide 650 oddTabLitP26N29 +
      (gramNodeWeight 26 30 : ℤ) * pairsWide 650 oddTabLitP26N30 +
      (gramNodeWeight 26 31 : ℤ) * pairsWide 650 oddTabLitP26N31 +
      zBias 256 650))

/-- The panel `26` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP26 : (oddTabPanelLitP26 : ℤ) = oddTabPanelSum 26 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP26N0, oddTabP26N1, oddTabP26N2, oddTabP26N3,
    oddTabP26N4, oddTabP26N5, oddTabP26N6, oddTabP26N7,
    oddTabP26N8, oddTabP26N9, oddTabP26N10, oddTabP26N11,
    oddTabP26N12, oddTabP26N13, oddTabP26N14, oddTabP26N15,
    oddTabP26N16, oddTabP26N17, oddTabP26N18, oddTabP26N19,
    oddTabP26N20, oddTabP26N21, oddTabP26N22, oddTabP26N23,
    oddTabP26N24, oddTabP26N25, oddTabP26N26, oddTabP26N27,
    oddTabP26N28, oddTabP26N29, oddTabP26N30, oddTabP26N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
