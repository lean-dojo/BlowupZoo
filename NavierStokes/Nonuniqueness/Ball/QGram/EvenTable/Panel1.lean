/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P1G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P1G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P1G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P1G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P1G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P1G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P1G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P1G3

/-!
# The even table kernel on panel `1`

The flags and the coefficient bounds of the `32` nodes of panel `1` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `1`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP1 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 1 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP1N0, evenTabFlagP1N1, evenTabFlagP1N2, evenTabFlagP1N3,
    evenTabFlagP1N4, evenTabFlagP1N5, evenTabFlagP1N6, evenTabFlagP1N7,
    evenTabFlagP1N8, evenTabFlagP1N9, evenTabFlagP1N10, evenTabFlagP1N11,
    evenTabFlagP1N12, evenTabFlagP1N13, evenTabFlagP1N14, evenTabFlagP1N15,
    evenTabFlagP1N16, evenTabFlagP1N17, evenTabFlagP1N18, evenTabFlagP1N19,
    evenTabFlagP1N20, evenTabFlagP1N21, evenTabFlagP1N22, evenTabFlagP1N23,
    evenTabFlagP1N24, evenTabFlagP1N25, evenTabFlagP1N26, evenTabFlagP1N27,
    evenTabFlagP1N28, evenTabFlagP1N29, evenTabFlagP1N30, evenTabFlagP1N31]

/-- At all `32` nodes of panel `1`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP1 : ∀ i < 32, evenTabAbsOk 1 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP1N0).2, (evenTabP1N1).2, (evenTabP1N2).2, (evenTabP1N3).2,
    (evenTabP1N4).2, (evenTabP1N5).2, (evenTabP1N6).2, (evenTabP1N7).2,
    (evenTabP1N8).2, (evenTabP1N9).2, (evenTabP1N10).2, (evenTabP1N11).2,
    (evenTabP1N12).2, (evenTabP1N13).2, (evenTabP1N14).2, (evenTabP1N15).2,
    (evenTabP1N16).2, (evenTabP1N17).2, (evenTabP1N18).2, (evenTabP1N19).2,
    (evenTabP1N20).2, (evenTabP1N21).2, (evenTabP1N22).2, (evenTabP1N23).2,
    (evenTabP1N24).2, (evenTabP1N25).2, (evenTabP1N26).2, (evenTabP1N27).2,
    (evenTabP1N28).2, (evenTabP1N29).2, (evenTabP1N30).2, (evenTabP1N31).2]

/-- The pair rows of the `32` nodes of panel `1` with the node weights, plus the bias. -/
def evenTabPanelLitP1 : ℕ := precomputed% 12160 0x013a0b928d10230d
  computed_nat% (Int.toNat (
      (gramNodeWeight 1 0 : ℤ) * pairsWide 380 evenTabLitP1N0 +
      (gramNodeWeight 1 1 : ℤ) * pairsWide 380 evenTabLitP1N1 +
      (gramNodeWeight 1 2 : ℤ) * pairsWide 380 evenTabLitP1N2 +
      (gramNodeWeight 1 3 : ℤ) * pairsWide 380 evenTabLitP1N3 +
      (gramNodeWeight 1 4 : ℤ) * pairsWide 380 evenTabLitP1N4 +
      (gramNodeWeight 1 5 : ℤ) * pairsWide 380 evenTabLitP1N5 +
      (gramNodeWeight 1 6 : ℤ) * pairsWide 380 evenTabLitP1N6 +
      (gramNodeWeight 1 7 : ℤ) * pairsWide 380 evenTabLitP1N7 +
      (gramNodeWeight 1 8 : ℤ) * pairsWide 380 evenTabLitP1N8 +
      (gramNodeWeight 1 9 : ℤ) * pairsWide 380 evenTabLitP1N9 +
      (gramNodeWeight 1 10 : ℤ) * pairsWide 380 evenTabLitP1N10 +
      (gramNodeWeight 1 11 : ℤ) * pairsWide 380 evenTabLitP1N11 +
      (gramNodeWeight 1 12 : ℤ) * pairsWide 380 evenTabLitP1N12 +
      (gramNodeWeight 1 13 : ℤ) * pairsWide 380 evenTabLitP1N13 +
      (gramNodeWeight 1 14 : ℤ) * pairsWide 380 evenTabLitP1N14 +
      (gramNodeWeight 1 15 : ℤ) * pairsWide 380 evenTabLitP1N15 +
      (gramNodeWeight 1 16 : ℤ) * pairsWide 380 evenTabLitP1N16 +
      (gramNodeWeight 1 17 : ℤ) * pairsWide 380 evenTabLitP1N17 +
      (gramNodeWeight 1 18 : ℤ) * pairsWide 380 evenTabLitP1N18 +
      (gramNodeWeight 1 19 : ℤ) * pairsWide 380 evenTabLitP1N19 +
      (gramNodeWeight 1 20 : ℤ) * pairsWide 380 evenTabLitP1N20 +
      (gramNodeWeight 1 21 : ℤ) * pairsWide 380 evenTabLitP1N21 +
      (gramNodeWeight 1 22 : ℤ) * pairsWide 380 evenTabLitP1N22 +
      (gramNodeWeight 1 23 : ℤ) * pairsWide 380 evenTabLitP1N23 +
      (gramNodeWeight 1 24 : ℤ) * pairsWide 380 evenTabLitP1N24 +
      (gramNodeWeight 1 25 : ℤ) * pairsWide 380 evenTabLitP1N25 +
      (gramNodeWeight 1 26 : ℤ) * pairsWide 380 evenTabLitP1N26 +
      (gramNodeWeight 1 27 : ℤ) * pairsWide 380 evenTabLitP1N27 +
      (gramNodeWeight 1 28 : ℤ) * pairsWide 380 evenTabLitP1N28 +
      (gramNodeWeight 1 29 : ℤ) * pairsWide 380 evenTabLitP1N29 +
      (gramNodeWeight 1 30 : ℤ) * pairsWide 380 evenTabLitP1N30 +
      (gramNodeWeight 1 31 : ℤ) * pairsWide 380 evenTabLitP1N31 +
      zBias 256 380))

/-- The panel `1` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP1 : (evenTabPanelLitP1 : ℤ) = evenTabPanelSum 1 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP1N0).1, (evenTabP1N1).1, (evenTabP1N2).1, (evenTabP1N3).1,
    (evenTabP1N4).1, (evenTabP1N5).1, (evenTabP1N6).1, (evenTabP1N7).1,
    (evenTabP1N8).1, (evenTabP1N9).1, (evenTabP1N10).1, (evenTabP1N11).1,
    (evenTabP1N12).1, (evenTabP1N13).1, (evenTabP1N14).1, (evenTabP1N15).1,
    (evenTabP1N16).1, (evenTabP1N17).1, (evenTabP1N18).1, (evenTabP1N19).1,
    (evenTabP1N20).1, (evenTabP1N21).1, (evenTabP1N22).1, (evenTabP1N23).1,
    (evenTabP1N24).1, (evenTabP1N25).1, (evenTabP1N26).1, (evenTabP1N27).1,
    (evenTabP1N28).1, (evenTabP1N29).1, (evenTabP1N30).1, (evenTabP1N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
