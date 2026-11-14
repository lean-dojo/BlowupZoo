/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P5G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P5G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P5G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P5G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P5G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P5G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P5G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P5G3

/-!
# The even table kernel on panel `5`

The flags and the coefficient bounds of the `32` nodes of panel `5` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `5`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP5 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 5 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP5N0, evenTabFlagP5N1, evenTabFlagP5N2, evenTabFlagP5N3,
    evenTabFlagP5N4, evenTabFlagP5N5, evenTabFlagP5N6, evenTabFlagP5N7,
    evenTabFlagP5N8, evenTabFlagP5N9, evenTabFlagP5N10, evenTabFlagP5N11,
    evenTabFlagP5N12, evenTabFlagP5N13, evenTabFlagP5N14, evenTabFlagP5N15,
    evenTabFlagP5N16, evenTabFlagP5N17, evenTabFlagP5N18, evenTabFlagP5N19,
    evenTabFlagP5N20, evenTabFlagP5N21, evenTabFlagP5N22, evenTabFlagP5N23,
    evenTabFlagP5N24, evenTabFlagP5N25, evenTabFlagP5N26, evenTabFlagP5N27,
    evenTabFlagP5N28, evenTabFlagP5N29, evenTabFlagP5N30, evenTabFlagP5N31]

/-- At all `32` nodes of panel `5`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP5 : ∀ i < 32, evenTabAbsOk 5 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP5N0).2, (evenTabP5N1).2, (evenTabP5N2).2, (evenTabP5N3).2,
    (evenTabP5N4).2, (evenTabP5N5).2, (evenTabP5N6).2, (evenTabP5N7).2,
    (evenTabP5N8).2, (evenTabP5N9).2, (evenTabP5N10).2, (evenTabP5N11).2,
    (evenTabP5N12).2, (evenTabP5N13).2, (evenTabP5N14).2, (evenTabP5N15).2,
    (evenTabP5N16).2, (evenTabP5N17).2, (evenTabP5N18).2, (evenTabP5N19).2,
    (evenTabP5N20).2, (evenTabP5N21).2, (evenTabP5N22).2, (evenTabP5N23).2,
    (evenTabP5N24).2, (evenTabP5N25).2, (evenTabP5N26).2, (evenTabP5N27).2,
    (evenTabP5N28).2, (evenTabP5N29).2, (evenTabP5N30).2, (evenTabP5N31).2]

/-- The pair rows of the `32` nodes of panel `5` with the node weights, plus the bias. -/
def evenTabPanelLitP5 : ℕ := precomputed% 12160 0x3584a4831f02f98d
  computed_nat% (Int.toNat (
      (gramNodeWeight 5 0 : ℤ) * pairsWide 380 evenTabLitP5N0 +
      (gramNodeWeight 5 1 : ℤ) * pairsWide 380 evenTabLitP5N1 +
      (gramNodeWeight 5 2 : ℤ) * pairsWide 380 evenTabLitP5N2 +
      (gramNodeWeight 5 3 : ℤ) * pairsWide 380 evenTabLitP5N3 +
      (gramNodeWeight 5 4 : ℤ) * pairsWide 380 evenTabLitP5N4 +
      (gramNodeWeight 5 5 : ℤ) * pairsWide 380 evenTabLitP5N5 +
      (gramNodeWeight 5 6 : ℤ) * pairsWide 380 evenTabLitP5N6 +
      (gramNodeWeight 5 7 : ℤ) * pairsWide 380 evenTabLitP5N7 +
      (gramNodeWeight 5 8 : ℤ) * pairsWide 380 evenTabLitP5N8 +
      (gramNodeWeight 5 9 : ℤ) * pairsWide 380 evenTabLitP5N9 +
      (gramNodeWeight 5 10 : ℤ) * pairsWide 380 evenTabLitP5N10 +
      (gramNodeWeight 5 11 : ℤ) * pairsWide 380 evenTabLitP5N11 +
      (gramNodeWeight 5 12 : ℤ) * pairsWide 380 evenTabLitP5N12 +
      (gramNodeWeight 5 13 : ℤ) * pairsWide 380 evenTabLitP5N13 +
      (gramNodeWeight 5 14 : ℤ) * pairsWide 380 evenTabLitP5N14 +
      (gramNodeWeight 5 15 : ℤ) * pairsWide 380 evenTabLitP5N15 +
      (gramNodeWeight 5 16 : ℤ) * pairsWide 380 evenTabLitP5N16 +
      (gramNodeWeight 5 17 : ℤ) * pairsWide 380 evenTabLitP5N17 +
      (gramNodeWeight 5 18 : ℤ) * pairsWide 380 evenTabLitP5N18 +
      (gramNodeWeight 5 19 : ℤ) * pairsWide 380 evenTabLitP5N19 +
      (gramNodeWeight 5 20 : ℤ) * pairsWide 380 evenTabLitP5N20 +
      (gramNodeWeight 5 21 : ℤ) * pairsWide 380 evenTabLitP5N21 +
      (gramNodeWeight 5 22 : ℤ) * pairsWide 380 evenTabLitP5N22 +
      (gramNodeWeight 5 23 : ℤ) * pairsWide 380 evenTabLitP5N23 +
      (gramNodeWeight 5 24 : ℤ) * pairsWide 380 evenTabLitP5N24 +
      (gramNodeWeight 5 25 : ℤ) * pairsWide 380 evenTabLitP5N25 +
      (gramNodeWeight 5 26 : ℤ) * pairsWide 380 evenTabLitP5N26 +
      (gramNodeWeight 5 27 : ℤ) * pairsWide 380 evenTabLitP5N27 +
      (gramNodeWeight 5 28 : ℤ) * pairsWide 380 evenTabLitP5N28 +
      (gramNodeWeight 5 29 : ℤ) * pairsWide 380 evenTabLitP5N29 +
      (gramNodeWeight 5 30 : ℤ) * pairsWide 380 evenTabLitP5N30 +
      (gramNodeWeight 5 31 : ℤ) * pairsWide 380 evenTabLitP5N31 +
      zBias 256 380))

/-- The panel `5` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP5 : (evenTabPanelLitP5 : ℤ) = evenTabPanelSum 5 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP5N0).1, (evenTabP5N1).1, (evenTabP5N2).1, (evenTabP5N3).1,
    (evenTabP5N4).1, (evenTabP5N5).1, (evenTabP5N6).1, (evenTabP5N7).1,
    (evenTabP5N8).1, (evenTabP5N9).1, (evenTabP5N10).1, (evenTabP5N11).1,
    (evenTabP5N12).1, (evenTabP5N13).1, (evenTabP5N14).1, (evenTabP5N15).1,
    (evenTabP5N16).1, (evenTabP5N17).1, (evenTabP5N18).1, (evenTabP5N19).1,
    (evenTabP5N20).1, (evenTabP5N21).1, (evenTabP5N22).1, (evenTabP5N23).1,
    (evenTabP5N24).1, (evenTabP5N25).1, (evenTabP5N26).1, (evenTabP5N27).1,
    (evenTabP5N28).1, (evenTabP5N29).1, (evenTabP5N30).1, (evenTabP5N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
