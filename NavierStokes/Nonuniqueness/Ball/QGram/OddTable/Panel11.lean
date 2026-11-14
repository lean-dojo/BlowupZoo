/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P11G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P11G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P11G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P11G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P11G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P11G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P11G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P11G3

/-!
# The odd table kernel on panel `11`

The flags of the `32` nodes of panel `11` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `11`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP11 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 11 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP11N0, oddTabFlagP11N1, oddTabFlagP11N2, oddTabFlagP11N3,
    oddTabFlagP11N4, oddTabFlagP11N5, oddTabFlagP11N6, oddTabFlagP11N7,
    oddTabFlagP11N8, oddTabFlagP11N9, oddTabFlagP11N10, oddTabFlagP11N11,
    oddTabFlagP11N12, oddTabFlagP11N13, oddTabFlagP11N14, oddTabFlagP11N15,
    oddTabFlagP11N16, oddTabFlagP11N17, oddTabFlagP11N18, oddTabFlagP11N19,
    oddTabFlagP11N20, oddTabFlagP11N21, oddTabFlagP11N22, oddTabFlagP11N23,
    oddTabFlagP11N24, oddTabFlagP11N25, oddTabFlagP11N26, oddTabFlagP11N27,
    oddTabFlagP11N28, oddTabFlagP11N29, oddTabFlagP11N30, oddTabFlagP11N31]

/-- The pair rows of the `32` nodes of panel `11` with the node weights, plus the bias. -/
def oddTabPanelLitP11 : ℕ := precomputed% 20800 0x1ed63dbee496c874
  computed_nat% (Int.toNat (
      (gramNodeWeight 11 0 : ℤ) * pairsWide 650 oddTabLitP11N0 +
      (gramNodeWeight 11 1 : ℤ) * pairsWide 650 oddTabLitP11N1 +
      (gramNodeWeight 11 2 : ℤ) * pairsWide 650 oddTabLitP11N2 +
      (gramNodeWeight 11 3 : ℤ) * pairsWide 650 oddTabLitP11N3 +
      (gramNodeWeight 11 4 : ℤ) * pairsWide 650 oddTabLitP11N4 +
      (gramNodeWeight 11 5 : ℤ) * pairsWide 650 oddTabLitP11N5 +
      (gramNodeWeight 11 6 : ℤ) * pairsWide 650 oddTabLitP11N6 +
      (gramNodeWeight 11 7 : ℤ) * pairsWide 650 oddTabLitP11N7 +
      (gramNodeWeight 11 8 : ℤ) * pairsWide 650 oddTabLitP11N8 +
      (gramNodeWeight 11 9 : ℤ) * pairsWide 650 oddTabLitP11N9 +
      (gramNodeWeight 11 10 : ℤ) * pairsWide 650 oddTabLitP11N10 +
      (gramNodeWeight 11 11 : ℤ) * pairsWide 650 oddTabLitP11N11 +
      (gramNodeWeight 11 12 : ℤ) * pairsWide 650 oddTabLitP11N12 +
      (gramNodeWeight 11 13 : ℤ) * pairsWide 650 oddTabLitP11N13 +
      (gramNodeWeight 11 14 : ℤ) * pairsWide 650 oddTabLitP11N14 +
      (gramNodeWeight 11 15 : ℤ) * pairsWide 650 oddTabLitP11N15 +
      (gramNodeWeight 11 16 : ℤ) * pairsWide 650 oddTabLitP11N16 +
      (gramNodeWeight 11 17 : ℤ) * pairsWide 650 oddTabLitP11N17 +
      (gramNodeWeight 11 18 : ℤ) * pairsWide 650 oddTabLitP11N18 +
      (gramNodeWeight 11 19 : ℤ) * pairsWide 650 oddTabLitP11N19 +
      (gramNodeWeight 11 20 : ℤ) * pairsWide 650 oddTabLitP11N20 +
      (gramNodeWeight 11 21 : ℤ) * pairsWide 650 oddTabLitP11N21 +
      (gramNodeWeight 11 22 : ℤ) * pairsWide 650 oddTabLitP11N22 +
      (gramNodeWeight 11 23 : ℤ) * pairsWide 650 oddTabLitP11N23 +
      (gramNodeWeight 11 24 : ℤ) * pairsWide 650 oddTabLitP11N24 +
      (gramNodeWeight 11 25 : ℤ) * pairsWide 650 oddTabLitP11N25 +
      (gramNodeWeight 11 26 : ℤ) * pairsWide 650 oddTabLitP11N26 +
      (gramNodeWeight 11 27 : ℤ) * pairsWide 650 oddTabLitP11N27 +
      (gramNodeWeight 11 28 : ℤ) * pairsWide 650 oddTabLitP11N28 +
      (gramNodeWeight 11 29 : ℤ) * pairsWide 650 oddTabLitP11N29 +
      (gramNodeWeight 11 30 : ℤ) * pairsWide 650 oddTabLitP11N30 +
      (gramNodeWeight 11 31 : ℤ) * pairsWide 650 oddTabLitP11N31 +
      zBias 256 650))

/-- The panel `11` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP11 : (oddTabPanelLitP11 : ℤ) = oddTabPanelSum 11 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP11N0, oddTabP11N1, oddTabP11N2, oddTabP11N3,
    oddTabP11N4, oddTabP11N5, oddTabP11N6, oddTabP11N7,
    oddTabP11N8, oddTabP11N9, oddTabP11N10, oddTabP11N11,
    oddTabP11N12, oddTabP11N13, oddTabP11N14, oddTabP11N15,
    oddTabP11N16, oddTabP11N17, oddTabP11N18, oddTabP11N19,
    oddTabP11N20, oddTabP11N21, oddTabP11N22, oddTabP11N23,
    oddTabP11N24, oddTabP11N25, oddTabP11N26, oddTabP11N27,
    oddTabP11N28, oddTabP11N29, oddTabP11N30, oddTabP11N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
