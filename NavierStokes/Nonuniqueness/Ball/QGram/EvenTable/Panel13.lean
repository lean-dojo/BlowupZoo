/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P13G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P13G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P13G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P13G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P13G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P13G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P13G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P13G3

/-!
# The even table kernel on panel `13`

The flags and the coefficient bounds of the `32` nodes of panel `13` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `13`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP13 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 13 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP13N0, evenTabFlagP13N1, evenTabFlagP13N2, evenTabFlagP13N3,
    evenTabFlagP13N4, evenTabFlagP13N5, evenTabFlagP13N6, evenTabFlagP13N7,
    evenTabFlagP13N8, evenTabFlagP13N9, evenTabFlagP13N10, evenTabFlagP13N11,
    evenTabFlagP13N12, evenTabFlagP13N13, evenTabFlagP13N14, evenTabFlagP13N15,
    evenTabFlagP13N16, evenTabFlagP13N17, evenTabFlagP13N18, evenTabFlagP13N19,
    evenTabFlagP13N20, evenTabFlagP13N21, evenTabFlagP13N22, evenTabFlagP13N23,
    evenTabFlagP13N24, evenTabFlagP13N25, evenTabFlagP13N26, evenTabFlagP13N27,
    evenTabFlagP13N28, evenTabFlagP13N29, evenTabFlagP13N30, evenTabFlagP13N31]

/-- At all `32` nodes of panel `13`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP13 : ∀ i < 32, evenTabAbsOk 13 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP13N0).2, (evenTabP13N1).2, (evenTabP13N2).2, (evenTabP13N3).2,
    (evenTabP13N4).2, (evenTabP13N5).2, (evenTabP13N6).2, (evenTabP13N7).2,
    (evenTabP13N8).2, (evenTabP13N9).2, (evenTabP13N10).2, (evenTabP13N11).2,
    (evenTabP13N12).2, (evenTabP13N13).2, (evenTabP13N14).2, (evenTabP13N15).2,
    (evenTabP13N16).2, (evenTabP13N17).2, (evenTabP13N18).2, (evenTabP13N19).2,
    (evenTabP13N20).2, (evenTabP13N21).2, (evenTabP13N22).2, (evenTabP13N23).2,
    (evenTabP13N24).2, (evenTabP13N25).2, (evenTabP13N26).2, (evenTabP13N27).2,
    (evenTabP13N28).2, (evenTabP13N29).2, (evenTabP13N30).2, (evenTabP13N31).2]

/-- The pair rows of the `32` nodes of panel `13` with the node weights, plus the bias. -/
def evenTabPanelLitP13 : ℕ := precomputed% 12160 0xa1f6b18f3d61ad26
  computed_nat% (Int.toNat (
      (gramNodeWeight 13 0 : ℤ) * pairsWide 380 evenTabLitP13N0 +
      (gramNodeWeight 13 1 : ℤ) * pairsWide 380 evenTabLitP13N1 +
      (gramNodeWeight 13 2 : ℤ) * pairsWide 380 evenTabLitP13N2 +
      (gramNodeWeight 13 3 : ℤ) * pairsWide 380 evenTabLitP13N3 +
      (gramNodeWeight 13 4 : ℤ) * pairsWide 380 evenTabLitP13N4 +
      (gramNodeWeight 13 5 : ℤ) * pairsWide 380 evenTabLitP13N5 +
      (gramNodeWeight 13 6 : ℤ) * pairsWide 380 evenTabLitP13N6 +
      (gramNodeWeight 13 7 : ℤ) * pairsWide 380 evenTabLitP13N7 +
      (gramNodeWeight 13 8 : ℤ) * pairsWide 380 evenTabLitP13N8 +
      (gramNodeWeight 13 9 : ℤ) * pairsWide 380 evenTabLitP13N9 +
      (gramNodeWeight 13 10 : ℤ) * pairsWide 380 evenTabLitP13N10 +
      (gramNodeWeight 13 11 : ℤ) * pairsWide 380 evenTabLitP13N11 +
      (gramNodeWeight 13 12 : ℤ) * pairsWide 380 evenTabLitP13N12 +
      (gramNodeWeight 13 13 : ℤ) * pairsWide 380 evenTabLitP13N13 +
      (gramNodeWeight 13 14 : ℤ) * pairsWide 380 evenTabLitP13N14 +
      (gramNodeWeight 13 15 : ℤ) * pairsWide 380 evenTabLitP13N15 +
      (gramNodeWeight 13 16 : ℤ) * pairsWide 380 evenTabLitP13N16 +
      (gramNodeWeight 13 17 : ℤ) * pairsWide 380 evenTabLitP13N17 +
      (gramNodeWeight 13 18 : ℤ) * pairsWide 380 evenTabLitP13N18 +
      (gramNodeWeight 13 19 : ℤ) * pairsWide 380 evenTabLitP13N19 +
      (gramNodeWeight 13 20 : ℤ) * pairsWide 380 evenTabLitP13N20 +
      (gramNodeWeight 13 21 : ℤ) * pairsWide 380 evenTabLitP13N21 +
      (gramNodeWeight 13 22 : ℤ) * pairsWide 380 evenTabLitP13N22 +
      (gramNodeWeight 13 23 : ℤ) * pairsWide 380 evenTabLitP13N23 +
      (gramNodeWeight 13 24 : ℤ) * pairsWide 380 evenTabLitP13N24 +
      (gramNodeWeight 13 25 : ℤ) * pairsWide 380 evenTabLitP13N25 +
      (gramNodeWeight 13 26 : ℤ) * pairsWide 380 evenTabLitP13N26 +
      (gramNodeWeight 13 27 : ℤ) * pairsWide 380 evenTabLitP13N27 +
      (gramNodeWeight 13 28 : ℤ) * pairsWide 380 evenTabLitP13N28 +
      (gramNodeWeight 13 29 : ℤ) * pairsWide 380 evenTabLitP13N29 +
      (gramNodeWeight 13 30 : ℤ) * pairsWide 380 evenTabLitP13N30 +
      (gramNodeWeight 13 31 : ℤ) * pairsWide 380 evenTabLitP13N31 +
      zBias 256 380))

/-- The panel `13` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP13 : (evenTabPanelLitP13 : ℤ) = evenTabPanelSum 13 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP13N0).1, (evenTabP13N1).1, (evenTabP13N2).1, (evenTabP13N3).1,
    (evenTabP13N4).1, (evenTabP13N5).1, (evenTabP13N6).1, (evenTabP13N7).1,
    (evenTabP13N8).1, (evenTabP13N9).1, (evenTabP13N10).1, (evenTabP13N11).1,
    (evenTabP13N12).1, (evenTabP13N13).1, (evenTabP13N14).1, (evenTabP13N15).1,
    (evenTabP13N16).1, (evenTabP13N17).1, (evenTabP13N18).1, (evenTabP13N19).1,
    (evenTabP13N20).1, (evenTabP13N21).1, (evenTabP13N22).1, (evenTabP13N23).1,
    (evenTabP13N24).1, (evenTabP13N25).1, (evenTabP13N26).1, (evenTabP13N27).1,
    (evenTabP13N28).1, (evenTabP13N29).1, (evenTabP13N30).1, (evenTabP13N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
