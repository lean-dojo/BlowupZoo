/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P34G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P34G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P34G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P34G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P34G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P34G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P34G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P34G3

/-!
# The even table kernel on panel `34`

The flags and the coefficient bounds of the `32` nodes of panel `34` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `34`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP34 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 34 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP34N0, evenTabFlagP34N1, evenTabFlagP34N2, evenTabFlagP34N3,
    evenTabFlagP34N4, evenTabFlagP34N5, evenTabFlagP34N6, evenTabFlagP34N7,
    evenTabFlagP34N8, evenTabFlagP34N9, evenTabFlagP34N10, evenTabFlagP34N11,
    evenTabFlagP34N12, evenTabFlagP34N13, evenTabFlagP34N14, evenTabFlagP34N15,
    evenTabFlagP34N16, evenTabFlagP34N17, evenTabFlagP34N18, evenTabFlagP34N19,
    evenTabFlagP34N20, evenTabFlagP34N21, evenTabFlagP34N22, evenTabFlagP34N23,
    evenTabFlagP34N24, evenTabFlagP34N25, evenTabFlagP34N26, evenTabFlagP34N27,
    evenTabFlagP34N28, evenTabFlagP34N29, evenTabFlagP34N30, evenTabFlagP34N31]

/-- At all `32` nodes of panel `34`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP34 : ∀ i < 32, evenTabAbsOk 34 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP34N0).2, (evenTabP34N1).2, (evenTabP34N2).2, (evenTabP34N3).2,
    (evenTabP34N4).2, (evenTabP34N5).2, (evenTabP34N6).2, (evenTabP34N7).2,
    (evenTabP34N8).2, (evenTabP34N9).2, (evenTabP34N10).2, (evenTabP34N11).2,
    (evenTabP34N12).2, (evenTabP34N13).2, (evenTabP34N14).2, (evenTabP34N15).2,
    (evenTabP34N16).2, (evenTabP34N17).2, (evenTabP34N18).2, (evenTabP34N19).2,
    (evenTabP34N20).2, (evenTabP34N21).2, (evenTabP34N22).2, (evenTabP34N23).2,
    (evenTabP34N24).2, (evenTabP34N25).2, (evenTabP34N26).2, (evenTabP34N27).2,
    (evenTabP34N28).2, (evenTabP34N29).2, (evenTabP34N30).2, (evenTabP34N31).2]

/-- The pair rows of the `32` nodes of panel `34` with the node weights, plus the bias. -/
def evenTabPanelLitP34 : ℕ := precomputed% 12160 0x9e915b5f170ef398
  computed_nat% (Int.toNat (
      (gramNodeWeight 34 0 : ℤ) * pairsWide 380 evenTabLitP34N0 +
      (gramNodeWeight 34 1 : ℤ) * pairsWide 380 evenTabLitP34N1 +
      (gramNodeWeight 34 2 : ℤ) * pairsWide 380 evenTabLitP34N2 +
      (gramNodeWeight 34 3 : ℤ) * pairsWide 380 evenTabLitP34N3 +
      (gramNodeWeight 34 4 : ℤ) * pairsWide 380 evenTabLitP34N4 +
      (gramNodeWeight 34 5 : ℤ) * pairsWide 380 evenTabLitP34N5 +
      (gramNodeWeight 34 6 : ℤ) * pairsWide 380 evenTabLitP34N6 +
      (gramNodeWeight 34 7 : ℤ) * pairsWide 380 evenTabLitP34N7 +
      (gramNodeWeight 34 8 : ℤ) * pairsWide 380 evenTabLitP34N8 +
      (gramNodeWeight 34 9 : ℤ) * pairsWide 380 evenTabLitP34N9 +
      (gramNodeWeight 34 10 : ℤ) * pairsWide 380 evenTabLitP34N10 +
      (gramNodeWeight 34 11 : ℤ) * pairsWide 380 evenTabLitP34N11 +
      (gramNodeWeight 34 12 : ℤ) * pairsWide 380 evenTabLitP34N12 +
      (gramNodeWeight 34 13 : ℤ) * pairsWide 380 evenTabLitP34N13 +
      (gramNodeWeight 34 14 : ℤ) * pairsWide 380 evenTabLitP34N14 +
      (gramNodeWeight 34 15 : ℤ) * pairsWide 380 evenTabLitP34N15 +
      (gramNodeWeight 34 16 : ℤ) * pairsWide 380 evenTabLitP34N16 +
      (gramNodeWeight 34 17 : ℤ) * pairsWide 380 evenTabLitP34N17 +
      (gramNodeWeight 34 18 : ℤ) * pairsWide 380 evenTabLitP34N18 +
      (gramNodeWeight 34 19 : ℤ) * pairsWide 380 evenTabLitP34N19 +
      (gramNodeWeight 34 20 : ℤ) * pairsWide 380 evenTabLitP34N20 +
      (gramNodeWeight 34 21 : ℤ) * pairsWide 380 evenTabLitP34N21 +
      (gramNodeWeight 34 22 : ℤ) * pairsWide 380 evenTabLitP34N22 +
      (gramNodeWeight 34 23 : ℤ) * pairsWide 380 evenTabLitP34N23 +
      (gramNodeWeight 34 24 : ℤ) * pairsWide 380 evenTabLitP34N24 +
      (gramNodeWeight 34 25 : ℤ) * pairsWide 380 evenTabLitP34N25 +
      (gramNodeWeight 34 26 : ℤ) * pairsWide 380 evenTabLitP34N26 +
      (gramNodeWeight 34 27 : ℤ) * pairsWide 380 evenTabLitP34N27 +
      (gramNodeWeight 34 28 : ℤ) * pairsWide 380 evenTabLitP34N28 +
      (gramNodeWeight 34 29 : ℤ) * pairsWide 380 evenTabLitP34N29 +
      (gramNodeWeight 34 30 : ℤ) * pairsWide 380 evenTabLitP34N30 +
      (gramNodeWeight 34 31 : ℤ) * pairsWide 380 evenTabLitP34N31 +
      zBias 256 380))

/-- The panel `34` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP34 : (evenTabPanelLitP34 : ℤ) = evenTabPanelSum 34 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP34N0).1, (evenTabP34N1).1, (evenTabP34N2).1, (evenTabP34N3).1,
    (evenTabP34N4).1, (evenTabP34N5).1, (evenTabP34N6).1, (evenTabP34N7).1,
    (evenTabP34N8).1, (evenTabP34N9).1, (evenTabP34N10).1, (evenTabP34N11).1,
    (evenTabP34N12).1, (evenTabP34N13).1, (evenTabP34N14).1, (evenTabP34N15).1,
    (evenTabP34N16).1, (evenTabP34N17).1, (evenTabP34N18).1, (evenTabP34N19).1,
    (evenTabP34N20).1, (evenTabP34N21).1, (evenTabP34N22).1, (evenTabP34N23).1,
    (evenTabP34N24).1, (evenTabP34N25).1, (evenTabP34N26).1, (evenTabP34N27).1,
    (evenTabP34N28).1, (evenTabP34N29).1, (evenTabP34N30).1, (evenTabP34N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
