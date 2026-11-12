/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P18G0
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P18G1
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P18G2
public import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P18G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P18G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P18G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P18G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.OddTable.P18G3

/-!
# The odd table kernel on panel `18`

The flags of the `32` nodes of panel `18` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `18`, the output of `oddTabOut` has `1` in its
`128`-bit flag slot `650`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem oddTabFlagsP18 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddTabOut 18 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [oddTabFlagP18N0, oddTabFlagP18N1, oddTabFlagP18N2, oddTabFlagP18N3,
    oddTabFlagP18N4, oddTabFlagP18N5, oddTabFlagP18N6, oddTabFlagP18N7,
    oddTabFlagP18N8, oddTabFlagP18N9, oddTabFlagP18N10, oddTabFlagP18N11,
    oddTabFlagP18N12, oddTabFlagP18N13, oddTabFlagP18N14, oddTabFlagP18N15,
    oddTabFlagP18N16, oddTabFlagP18N17, oddTabFlagP18N18, oddTabFlagP18N19,
    oddTabFlagP18N20, oddTabFlagP18N21, oddTabFlagP18N22, oddTabFlagP18N23,
    oddTabFlagP18N24, oddTabFlagP18N25, oddTabFlagP18N26, oddTabFlagP18N27,
    oddTabFlagP18N28, oddTabFlagP18N29, oddTabFlagP18N30, oddTabFlagP18N31]

/-- The pair rows of the `32` nodes of panel `18` with the node weights, plus the bias. -/
def oddTabPanelLitP18 : ℕ := precomputed% 20800 0xa842872c80f6fac7
  computed_nat% (Int.toNat (
      (gramNodeWeight 18 0 : ℤ) * pairsWide 650 oddTabLitP18N0 +
      (gramNodeWeight 18 1 : ℤ) * pairsWide 650 oddTabLitP18N1 +
      (gramNodeWeight 18 2 : ℤ) * pairsWide 650 oddTabLitP18N2 +
      (gramNodeWeight 18 3 : ℤ) * pairsWide 650 oddTabLitP18N3 +
      (gramNodeWeight 18 4 : ℤ) * pairsWide 650 oddTabLitP18N4 +
      (gramNodeWeight 18 5 : ℤ) * pairsWide 650 oddTabLitP18N5 +
      (gramNodeWeight 18 6 : ℤ) * pairsWide 650 oddTabLitP18N6 +
      (gramNodeWeight 18 7 : ℤ) * pairsWide 650 oddTabLitP18N7 +
      (gramNodeWeight 18 8 : ℤ) * pairsWide 650 oddTabLitP18N8 +
      (gramNodeWeight 18 9 : ℤ) * pairsWide 650 oddTabLitP18N9 +
      (gramNodeWeight 18 10 : ℤ) * pairsWide 650 oddTabLitP18N10 +
      (gramNodeWeight 18 11 : ℤ) * pairsWide 650 oddTabLitP18N11 +
      (gramNodeWeight 18 12 : ℤ) * pairsWide 650 oddTabLitP18N12 +
      (gramNodeWeight 18 13 : ℤ) * pairsWide 650 oddTabLitP18N13 +
      (gramNodeWeight 18 14 : ℤ) * pairsWide 650 oddTabLitP18N14 +
      (gramNodeWeight 18 15 : ℤ) * pairsWide 650 oddTabLitP18N15 +
      (gramNodeWeight 18 16 : ℤ) * pairsWide 650 oddTabLitP18N16 +
      (gramNodeWeight 18 17 : ℤ) * pairsWide 650 oddTabLitP18N17 +
      (gramNodeWeight 18 18 : ℤ) * pairsWide 650 oddTabLitP18N18 +
      (gramNodeWeight 18 19 : ℤ) * pairsWide 650 oddTabLitP18N19 +
      (gramNodeWeight 18 20 : ℤ) * pairsWide 650 oddTabLitP18N20 +
      (gramNodeWeight 18 21 : ℤ) * pairsWide 650 oddTabLitP18N21 +
      (gramNodeWeight 18 22 : ℤ) * pairsWide 650 oddTabLitP18N22 +
      (gramNodeWeight 18 23 : ℤ) * pairsWide 650 oddTabLitP18N23 +
      (gramNodeWeight 18 24 : ℤ) * pairsWide 650 oddTabLitP18N24 +
      (gramNodeWeight 18 25 : ℤ) * pairsWide 650 oddTabLitP18N25 +
      (gramNodeWeight 18 26 : ℤ) * pairsWide 650 oddTabLitP18N26 +
      (gramNodeWeight 18 27 : ℤ) * pairsWide 650 oddTabLitP18N27 +
      (gramNodeWeight 18 28 : ℤ) * pairsWide 650 oddTabLitP18N28 +
      (gramNodeWeight 18 29 : ℤ) * pairsWide 650 oddTabLitP18N29 +
      (gramNodeWeight 18 30 : ℤ) * pairsWide 650 oddTabLitP18N30 +
      (gramNodeWeight 18 31 : ℤ) * pairsWide 650 oddTabLitP18N31 +
      zBias 256 650))

/-- The panel `18` literal for `oddTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`.
`pairsWide 650` widens the `650` signed pair slots from `128` to `256` bits before weighting. -/
theorem oddTabPanelP18 : (oddTabPanelLitP18 : ℤ) = oddTabPanelSum 18 + zBias 256 650 := by
  unfold oddTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [oddTabP18N0, oddTabP18N1, oddTabP18N2, oddTabP18N3,
    oddTabP18N4, oddTabP18N5, oddTabP18N6, oddTabP18N7,
    oddTabP18N8, oddTabP18N9, oddTabP18N10, oddTabP18N11,
    oddTabP18N12, oddTabP18N13, oddTabP18N14, oddTabP18N15,
    oddTabP18N16, oddTabP18N17, oddTabP18N18, oddTabP18N19,
    oddTabP18N20, oddTabP18N21, oddTabP18N22, oddTabP18N23,
    oddTabP18N24, oddTabP18N25, oddTabP18N26, oddTabP18N27,
    oddTabP18N28, oddTabP18N29, oddTabP18N30, oddTabP18N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
