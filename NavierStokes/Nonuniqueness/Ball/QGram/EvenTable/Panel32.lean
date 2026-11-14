/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P32G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P32G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P32G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P32G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P32G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P32G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P32G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P32G3

/-!
# The even table kernel on panel `32`

The flags and the coefficient bounds of the `32` nodes of panel `32` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `32`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP32 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 32 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP32N0, evenTabFlagP32N1, evenTabFlagP32N2, evenTabFlagP32N3,
    evenTabFlagP32N4, evenTabFlagP32N5, evenTabFlagP32N6, evenTabFlagP32N7,
    evenTabFlagP32N8, evenTabFlagP32N9, evenTabFlagP32N10, evenTabFlagP32N11,
    evenTabFlagP32N12, evenTabFlagP32N13, evenTabFlagP32N14, evenTabFlagP32N15,
    evenTabFlagP32N16, evenTabFlagP32N17, evenTabFlagP32N18, evenTabFlagP32N19,
    evenTabFlagP32N20, evenTabFlagP32N21, evenTabFlagP32N22, evenTabFlagP32N23,
    evenTabFlagP32N24, evenTabFlagP32N25, evenTabFlagP32N26, evenTabFlagP32N27,
    evenTabFlagP32N28, evenTabFlagP32N29, evenTabFlagP32N30, evenTabFlagP32N31]

/-- At all `32` nodes of panel `32`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP32 : ∀ i < 32, evenTabAbsOk 32 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP32N0).2, (evenTabP32N1).2, (evenTabP32N2).2, (evenTabP32N3).2,
    (evenTabP32N4).2, (evenTabP32N5).2, (evenTabP32N6).2, (evenTabP32N7).2,
    (evenTabP32N8).2, (evenTabP32N9).2, (evenTabP32N10).2, (evenTabP32N11).2,
    (evenTabP32N12).2, (evenTabP32N13).2, (evenTabP32N14).2, (evenTabP32N15).2,
    (evenTabP32N16).2, (evenTabP32N17).2, (evenTabP32N18).2, (evenTabP32N19).2,
    (evenTabP32N20).2, (evenTabP32N21).2, (evenTabP32N22).2, (evenTabP32N23).2,
    (evenTabP32N24).2, (evenTabP32N25).2, (evenTabP32N26).2, (evenTabP32N27).2,
    (evenTabP32N28).2, (evenTabP32N29).2, (evenTabP32N30).2, (evenTabP32N31).2]

/-- The pair rows of the `32` nodes of panel `32` with the node weights, plus the bias. -/
def evenTabPanelLitP32 : ℕ := precomputed% 12160 0xe2c0199c3d8d12d5
  computed_nat% (Int.toNat (
      (gramNodeWeight 32 0 : ℤ) * pairsWide 380 evenTabLitP32N0 +
      (gramNodeWeight 32 1 : ℤ) * pairsWide 380 evenTabLitP32N1 +
      (gramNodeWeight 32 2 : ℤ) * pairsWide 380 evenTabLitP32N2 +
      (gramNodeWeight 32 3 : ℤ) * pairsWide 380 evenTabLitP32N3 +
      (gramNodeWeight 32 4 : ℤ) * pairsWide 380 evenTabLitP32N4 +
      (gramNodeWeight 32 5 : ℤ) * pairsWide 380 evenTabLitP32N5 +
      (gramNodeWeight 32 6 : ℤ) * pairsWide 380 evenTabLitP32N6 +
      (gramNodeWeight 32 7 : ℤ) * pairsWide 380 evenTabLitP32N7 +
      (gramNodeWeight 32 8 : ℤ) * pairsWide 380 evenTabLitP32N8 +
      (gramNodeWeight 32 9 : ℤ) * pairsWide 380 evenTabLitP32N9 +
      (gramNodeWeight 32 10 : ℤ) * pairsWide 380 evenTabLitP32N10 +
      (gramNodeWeight 32 11 : ℤ) * pairsWide 380 evenTabLitP32N11 +
      (gramNodeWeight 32 12 : ℤ) * pairsWide 380 evenTabLitP32N12 +
      (gramNodeWeight 32 13 : ℤ) * pairsWide 380 evenTabLitP32N13 +
      (gramNodeWeight 32 14 : ℤ) * pairsWide 380 evenTabLitP32N14 +
      (gramNodeWeight 32 15 : ℤ) * pairsWide 380 evenTabLitP32N15 +
      (gramNodeWeight 32 16 : ℤ) * pairsWide 380 evenTabLitP32N16 +
      (gramNodeWeight 32 17 : ℤ) * pairsWide 380 evenTabLitP32N17 +
      (gramNodeWeight 32 18 : ℤ) * pairsWide 380 evenTabLitP32N18 +
      (gramNodeWeight 32 19 : ℤ) * pairsWide 380 evenTabLitP32N19 +
      (gramNodeWeight 32 20 : ℤ) * pairsWide 380 evenTabLitP32N20 +
      (gramNodeWeight 32 21 : ℤ) * pairsWide 380 evenTabLitP32N21 +
      (gramNodeWeight 32 22 : ℤ) * pairsWide 380 evenTabLitP32N22 +
      (gramNodeWeight 32 23 : ℤ) * pairsWide 380 evenTabLitP32N23 +
      (gramNodeWeight 32 24 : ℤ) * pairsWide 380 evenTabLitP32N24 +
      (gramNodeWeight 32 25 : ℤ) * pairsWide 380 evenTabLitP32N25 +
      (gramNodeWeight 32 26 : ℤ) * pairsWide 380 evenTabLitP32N26 +
      (gramNodeWeight 32 27 : ℤ) * pairsWide 380 evenTabLitP32N27 +
      (gramNodeWeight 32 28 : ℤ) * pairsWide 380 evenTabLitP32N28 +
      (gramNodeWeight 32 29 : ℤ) * pairsWide 380 evenTabLitP32N29 +
      (gramNodeWeight 32 30 : ℤ) * pairsWide 380 evenTabLitP32N30 +
      (gramNodeWeight 32 31 : ℤ) * pairsWide 380 evenTabLitP32N31 +
      zBias 256 380))

/-- The panel `32` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP32 : (evenTabPanelLitP32 : ℤ) = evenTabPanelSum 32 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP32N0).1, (evenTabP32N1).1, (evenTabP32N2).1, (evenTabP32N3).1,
    (evenTabP32N4).1, (evenTabP32N5).1, (evenTabP32N6).1, (evenTabP32N7).1,
    (evenTabP32N8).1, (evenTabP32N9).1, (evenTabP32N10).1, (evenTabP32N11).1,
    (evenTabP32N12).1, (evenTabP32N13).1, (evenTabP32N14).1, (evenTabP32N15).1,
    (evenTabP32N16).1, (evenTabP32N17).1, (evenTabP32N18).1, (evenTabP32N19).1,
    (evenTabP32N20).1, (evenTabP32N21).1, (evenTabP32N22).1, (evenTabP32N23).1,
    (evenTabP32N24).1, (evenTabP32N25).1, (evenTabP32N26).1, (evenTabP32N27).1,
    (evenTabP32N28).1, (evenTabP32N29).1, (evenTabP32N30).1, (evenTabP32N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
