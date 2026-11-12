/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P33G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P33G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P33G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P33G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P33G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P33G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P33G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P33G3

/-!
# The even table kernel on panel `33`

The flags and the coefficient bounds of the `32` nodes of panel `33` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `33`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP33 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 33 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP33N0, evenTabFlagP33N1, evenTabFlagP33N2, evenTabFlagP33N3,
    evenTabFlagP33N4, evenTabFlagP33N5, evenTabFlagP33N6, evenTabFlagP33N7,
    evenTabFlagP33N8, evenTabFlagP33N9, evenTabFlagP33N10, evenTabFlagP33N11,
    evenTabFlagP33N12, evenTabFlagP33N13, evenTabFlagP33N14, evenTabFlagP33N15,
    evenTabFlagP33N16, evenTabFlagP33N17, evenTabFlagP33N18, evenTabFlagP33N19,
    evenTabFlagP33N20, evenTabFlagP33N21, evenTabFlagP33N22, evenTabFlagP33N23,
    evenTabFlagP33N24, evenTabFlagP33N25, evenTabFlagP33N26, evenTabFlagP33N27,
    evenTabFlagP33N28, evenTabFlagP33N29, evenTabFlagP33N30, evenTabFlagP33N31]

/-- At all `32` nodes of panel `33`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP33 : ∀ i < 32, evenTabAbsOk 33 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP33N0).2, (evenTabP33N1).2, (evenTabP33N2).2, (evenTabP33N3).2,
    (evenTabP33N4).2, (evenTabP33N5).2, (evenTabP33N6).2, (evenTabP33N7).2,
    (evenTabP33N8).2, (evenTabP33N9).2, (evenTabP33N10).2, (evenTabP33N11).2,
    (evenTabP33N12).2, (evenTabP33N13).2, (evenTabP33N14).2, (evenTabP33N15).2,
    (evenTabP33N16).2, (evenTabP33N17).2, (evenTabP33N18).2, (evenTabP33N19).2,
    (evenTabP33N20).2, (evenTabP33N21).2, (evenTabP33N22).2, (evenTabP33N23).2,
    (evenTabP33N24).2, (evenTabP33N25).2, (evenTabP33N26).2, (evenTabP33N27).2,
    (evenTabP33N28).2, (evenTabP33N29).2, (evenTabP33N30).2, (evenTabP33N31).2]

/-- The pair rows of the `32` nodes of panel `33` with the node weights, plus the bias. -/
def evenTabPanelLitP33 : ℕ := precomputed% 12160 0x1af8680c4def51c9
  computed_nat% (Int.toNat (
      (gramNodeWeight 33 0 : ℤ) * pairsWide 380 evenTabLitP33N0 +
      (gramNodeWeight 33 1 : ℤ) * pairsWide 380 evenTabLitP33N1 +
      (gramNodeWeight 33 2 : ℤ) * pairsWide 380 evenTabLitP33N2 +
      (gramNodeWeight 33 3 : ℤ) * pairsWide 380 evenTabLitP33N3 +
      (gramNodeWeight 33 4 : ℤ) * pairsWide 380 evenTabLitP33N4 +
      (gramNodeWeight 33 5 : ℤ) * pairsWide 380 evenTabLitP33N5 +
      (gramNodeWeight 33 6 : ℤ) * pairsWide 380 evenTabLitP33N6 +
      (gramNodeWeight 33 7 : ℤ) * pairsWide 380 evenTabLitP33N7 +
      (gramNodeWeight 33 8 : ℤ) * pairsWide 380 evenTabLitP33N8 +
      (gramNodeWeight 33 9 : ℤ) * pairsWide 380 evenTabLitP33N9 +
      (gramNodeWeight 33 10 : ℤ) * pairsWide 380 evenTabLitP33N10 +
      (gramNodeWeight 33 11 : ℤ) * pairsWide 380 evenTabLitP33N11 +
      (gramNodeWeight 33 12 : ℤ) * pairsWide 380 evenTabLitP33N12 +
      (gramNodeWeight 33 13 : ℤ) * pairsWide 380 evenTabLitP33N13 +
      (gramNodeWeight 33 14 : ℤ) * pairsWide 380 evenTabLitP33N14 +
      (gramNodeWeight 33 15 : ℤ) * pairsWide 380 evenTabLitP33N15 +
      (gramNodeWeight 33 16 : ℤ) * pairsWide 380 evenTabLitP33N16 +
      (gramNodeWeight 33 17 : ℤ) * pairsWide 380 evenTabLitP33N17 +
      (gramNodeWeight 33 18 : ℤ) * pairsWide 380 evenTabLitP33N18 +
      (gramNodeWeight 33 19 : ℤ) * pairsWide 380 evenTabLitP33N19 +
      (gramNodeWeight 33 20 : ℤ) * pairsWide 380 evenTabLitP33N20 +
      (gramNodeWeight 33 21 : ℤ) * pairsWide 380 evenTabLitP33N21 +
      (gramNodeWeight 33 22 : ℤ) * pairsWide 380 evenTabLitP33N22 +
      (gramNodeWeight 33 23 : ℤ) * pairsWide 380 evenTabLitP33N23 +
      (gramNodeWeight 33 24 : ℤ) * pairsWide 380 evenTabLitP33N24 +
      (gramNodeWeight 33 25 : ℤ) * pairsWide 380 evenTabLitP33N25 +
      (gramNodeWeight 33 26 : ℤ) * pairsWide 380 evenTabLitP33N26 +
      (gramNodeWeight 33 27 : ℤ) * pairsWide 380 evenTabLitP33N27 +
      (gramNodeWeight 33 28 : ℤ) * pairsWide 380 evenTabLitP33N28 +
      (gramNodeWeight 33 29 : ℤ) * pairsWide 380 evenTabLitP33N29 +
      (gramNodeWeight 33 30 : ℤ) * pairsWide 380 evenTabLitP33N30 +
      (gramNodeWeight 33 31 : ℤ) * pairsWide 380 evenTabLitP33N31 +
      zBias 256 380))

/-- The panel `33` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP33 : (evenTabPanelLitP33 : ℤ) = evenTabPanelSum 33 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP33N0).1, (evenTabP33N1).1, (evenTabP33N2).1, (evenTabP33N3).1,
    (evenTabP33N4).1, (evenTabP33N5).1, (evenTabP33N6).1, (evenTabP33N7).1,
    (evenTabP33N8).1, (evenTabP33N9).1, (evenTabP33N10).1, (evenTabP33N11).1,
    (evenTabP33N12).1, (evenTabP33N13).1, (evenTabP33N14).1, (evenTabP33N15).1,
    (evenTabP33N16).1, (evenTabP33N17).1, (evenTabP33N18).1, (evenTabP33N19).1,
    (evenTabP33N20).1, (evenTabP33N21).1, (evenTabP33N22).1, (evenTabP33N23).1,
    (evenTabP33N24).1, (evenTabP33N25).1, (evenTabP33N26).1, (evenTabP33N27).1,
    (evenTabP33N28).1, (evenTabP33N29).1, (evenTabP33N30).1, (evenTabP33N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
