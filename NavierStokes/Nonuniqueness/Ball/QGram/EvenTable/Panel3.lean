/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P3G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P3G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P3G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P3G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P3G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P3G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P3G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P3G3

/-!
# The even table kernel on panel `3`

The flags and the coefficient bounds of the `32` nodes of panel `3` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `3`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP3 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 3 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP3N0, evenTabFlagP3N1, evenTabFlagP3N2, evenTabFlagP3N3,
    evenTabFlagP3N4, evenTabFlagP3N5, evenTabFlagP3N6, evenTabFlagP3N7,
    evenTabFlagP3N8, evenTabFlagP3N9, evenTabFlagP3N10, evenTabFlagP3N11,
    evenTabFlagP3N12, evenTabFlagP3N13, evenTabFlagP3N14, evenTabFlagP3N15,
    evenTabFlagP3N16, evenTabFlagP3N17, evenTabFlagP3N18, evenTabFlagP3N19,
    evenTabFlagP3N20, evenTabFlagP3N21, evenTabFlagP3N22, evenTabFlagP3N23,
    evenTabFlagP3N24, evenTabFlagP3N25, evenTabFlagP3N26, evenTabFlagP3N27,
    evenTabFlagP3N28, evenTabFlagP3N29, evenTabFlagP3N30, evenTabFlagP3N31]

/-- At all `32` nodes of panel `3`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP3 : ∀ i < 32, evenTabAbsOk 3 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP3N0).2, (evenTabP3N1).2, (evenTabP3N2).2, (evenTabP3N3).2,
    (evenTabP3N4).2, (evenTabP3N5).2, (evenTabP3N6).2, (evenTabP3N7).2,
    (evenTabP3N8).2, (evenTabP3N9).2, (evenTabP3N10).2, (evenTabP3N11).2,
    (evenTabP3N12).2, (evenTabP3N13).2, (evenTabP3N14).2, (evenTabP3N15).2,
    (evenTabP3N16).2, (evenTabP3N17).2, (evenTabP3N18).2, (evenTabP3N19).2,
    (evenTabP3N20).2, (evenTabP3N21).2, (evenTabP3N22).2, (evenTabP3N23).2,
    (evenTabP3N24).2, (evenTabP3N25).2, (evenTabP3N26).2, (evenTabP3N27).2,
    (evenTabP3N28).2, (evenTabP3N29).2, (evenTabP3N30).2, (evenTabP3N31).2]

/-- The pair rows of the `32` nodes of panel `3` with the node weights, plus the bias. -/
def evenTabPanelLitP3 : ℕ := precomputed% 12160 0xd1d1620e00001132
  computed_nat% (Int.toNat (
      (gramNodeWeight 3 0 : ℤ) * pairsWide 380 evenTabLitP3N0 +
      (gramNodeWeight 3 1 : ℤ) * pairsWide 380 evenTabLitP3N1 +
      (gramNodeWeight 3 2 : ℤ) * pairsWide 380 evenTabLitP3N2 +
      (gramNodeWeight 3 3 : ℤ) * pairsWide 380 evenTabLitP3N3 +
      (gramNodeWeight 3 4 : ℤ) * pairsWide 380 evenTabLitP3N4 +
      (gramNodeWeight 3 5 : ℤ) * pairsWide 380 evenTabLitP3N5 +
      (gramNodeWeight 3 6 : ℤ) * pairsWide 380 evenTabLitP3N6 +
      (gramNodeWeight 3 7 : ℤ) * pairsWide 380 evenTabLitP3N7 +
      (gramNodeWeight 3 8 : ℤ) * pairsWide 380 evenTabLitP3N8 +
      (gramNodeWeight 3 9 : ℤ) * pairsWide 380 evenTabLitP3N9 +
      (gramNodeWeight 3 10 : ℤ) * pairsWide 380 evenTabLitP3N10 +
      (gramNodeWeight 3 11 : ℤ) * pairsWide 380 evenTabLitP3N11 +
      (gramNodeWeight 3 12 : ℤ) * pairsWide 380 evenTabLitP3N12 +
      (gramNodeWeight 3 13 : ℤ) * pairsWide 380 evenTabLitP3N13 +
      (gramNodeWeight 3 14 : ℤ) * pairsWide 380 evenTabLitP3N14 +
      (gramNodeWeight 3 15 : ℤ) * pairsWide 380 evenTabLitP3N15 +
      (gramNodeWeight 3 16 : ℤ) * pairsWide 380 evenTabLitP3N16 +
      (gramNodeWeight 3 17 : ℤ) * pairsWide 380 evenTabLitP3N17 +
      (gramNodeWeight 3 18 : ℤ) * pairsWide 380 evenTabLitP3N18 +
      (gramNodeWeight 3 19 : ℤ) * pairsWide 380 evenTabLitP3N19 +
      (gramNodeWeight 3 20 : ℤ) * pairsWide 380 evenTabLitP3N20 +
      (gramNodeWeight 3 21 : ℤ) * pairsWide 380 evenTabLitP3N21 +
      (gramNodeWeight 3 22 : ℤ) * pairsWide 380 evenTabLitP3N22 +
      (gramNodeWeight 3 23 : ℤ) * pairsWide 380 evenTabLitP3N23 +
      (gramNodeWeight 3 24 : ℤ) * pairsWide 380 evenTabLitP3N24 +
      (gramNodeWeight 3 25 : ℤ) * pairsWide 380 evenTabLitP3N25 +
      (gramNodeWeight 3 26 : ℤ) * pairsWide 380 evenTabLitP3N26 +
      (gramNodeWeight 3 27 : ℤ) * pairsWide 380 evenTabLitP3N27 +
      (gramNodeWeight 3 28 : ℤ) * pairsWide 380 evenTabLitP3N28 +
      (gramNodeWeight 3 29 : ℤ) * pairsWide 380 evenTabLitP3N29 +
      (gramNodeWeight 3 30 : ℤ) * pairsWide 380 evenTabLitP3N30 +
      (gramNodeWeight 3 31 : ℤ) * pairsWide 380 evenTabLitP3N31 +
      zBias 256 380))

/-- The panel `3` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP3 : (evenTabPanelLitP3 : ℤ) = evenTabPanelSum 3 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP3N0).1, (evenTabP3N1).1, (evenTabP3N2).1, (evenTabP3N3).1,
    (evenTabP3N4).1, (evenTabP3N5).1, (evenTabP3N6).1, (evenTabP3N7).1,
    (evenTabP3N8).1, (evenTabP3N9).1, (evenTabP3N10).1, (evenTabP3N11).1,
    (evenTabP3N12).1, (evenTabP3N13).1, (evenTabP3N14).1, (evenTabP3N15).1,
    (evenTabP3N16).1, (evenTabP3N17).1, (evenTabP3N18).1, (evenTabP3N19).1,
    (evenTabP3N20).1, (evenTabP3N21).1, (evenTabP3N22).1, (evenTabP3N23).1,
    (evenTabP3N24).1, (evenTabP3N25).1, (evenTabP3N26).1, (evenTabP3N27).1,
    (evenTabP3N28).1, (evenTabP3N29).1, (evenTabP3N30).1, (evenTabP3N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
