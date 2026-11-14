/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P19G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P19G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P19G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P19G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P19G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P19G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P19G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P19G3

/-!
# The even table kernel on panel `19`

The flags and the coefficient bounds of the `32` nodes of panel `19` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `19`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP19 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 19 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP19N0, evenTabFlagP19N1, evenTabFlagP19N2, evenTabFlagP19N3,
    evenTabFlagP19N4, evenTabFlagP19N5, evenTabFlagP19N6, evenTabFlagP19N7,
    evenTabFlagP19N8, evenTabFlagP19N9, evenTabFlagP19N10, evenTabFlagP19N11,
    evenTabFlagP19N12, evenTabFlagP19N13, evenTabFlagP19N14, evenTabFlagP19N15,
    evenTabFlagP19N16, evenTabFlagP19N17, evenTabFlagP19N18, evenTabFlagP19N19,
    evenTabFlagP19N20, evenTabFlagP19N21, evenTabFlagP19N22, evenTabFlagP19N23,
    evenTabFlagP19N24, evenTabFlagP19N25, evenTabFlagP19N26, evenTabFlagP19N27,
    evenTabFlagP19N28, evenTabFlagP19N29, evenTabFlagP19N30, evenTabFlagP19N31]

/-- At all `32` nodes of panel `19`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP19 : ∀ i < 32, evenTabAbsOk 19 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP19N0).2, (evenTabP19N1).2, (evenTabP19N2).2, (evenTabP19N3).2,
    (evenTabP19N4).2, (evenTabP19N5).2, (evenTabP19N6).2, (evenTabP19N7).2,
    (evenTabP19N8).2, (evenTabP19N9).2, (evenTabP19N10).2, (evenTabP19N11).2,
    (evenTabP19N12).2, (evenTabP19N13).2, (evenTabP19N14).2, (evenTabP19N15).2,
    (evenTabP19N16).2, (evenTabP19N17).2, (evenTabP19N18).2, (evenTabP19N19).2,
    (evenTabP19N20).2, (evenTabP19N21).2, (evenTabP19N22).2, (evenTabP19N23).2,
    (evenTabP19N24).2, (evenTabP19N25).2, (evenTabP19N26).2, (evenTabP19N27).2,
    (evenTabP19N28).2, (evenTabP19N29).2, (evenTabP19N30).2, (evenTabP19N31).2]

/-- The pair rows of the `32` nodes of panel `19` with the node weights, plus the bias. -/
def evenTabPanelLitP19 : ℕ := precomputed% 12160 0x77c63bee18078b82
  computed_nat% (Int.toNat (
      (gramNodeWeight 19 0 : ℤ) * pairsWide 380 evenTabLitP19N0 +
      (gramNodeWeight 19 1 : ℤ) * pairsWide 380 evenTabLitP19N1 +
      (gramNodeWeight 19 2 : ℤ) * pairsWide 380 evenTabLitP19N2 +
      (gramNodeWeight 19 3 : ℤ) * pairsWide 380 evenTabLitP19N3 +
      (gramNodeWeight 19 4 : ℤ) * pairsWide 380 evenTabLitP19N4 +
      (gramNodeWeight 19 5 : ℤ) * pairsWide 380 evenTabLitP19N5 +
      (gramNodeWeight 19 6 : ℤ) * pairsWide 380 evenTabLitP19N6 +
      (gramNodeWeight 19 7 : ℤ) * pairsWide 380 evenTabLitP19N7 +
      (gramNodeWeight 19 8 : ℤ) * pairsWide 380 evenTabLitP19N8 +
      (gramNodeWeight 19 9 : ℤ) * pairsWide 380 evenTabLitP19N9 +
      (gramNodeWeight 19 10 : ℤ) * pairsWide 380 evenTabLitP19N10 +
      (gramNodeWeight 19 11 : ℤ) * pairsWide 380 evenTabLitP19N11 +
      (gramNodeWeight 19 12 : ℤ) * pairsWide 380 evenTabLitP19N12 +
      (gramNodeWeight 19 13 : ℤ) * pairsWide 380 evenTabLitP19N13 +
      (gramNodeWeight 19 14 : ℤ) * pairsWide 380 evenTabLitP19N14 +
      (gramNodeWeight 19 15 : ℤ) * pairsWide 380 evenTabLitP19N15 +
      (gramNodeWeight 19 16 : ℤ) * pairsWide 380 evenTabLitP19N16 +
      (gramNodeWeight 19 17 : ℤ) * pairsWide 380 evenTabLitP19N17 +
      (gramNodeWeight 19 18 : ℤ) * pairsWide 380 evenTabLitP19N18 +
      (gramNodeWeight 19 19 : ℤ) * pairsWide 380 evenTabLitP19N19 +
      (gramNodeWeight 19 20 : ℤ) * pairsWide 380 evenTabLitP19N20 +
      (gramNodeWeight 19 21 : ℤ) * pairsWide 380 evenTabLitP19N21 +
      (gramNodeWeight 19 22 : ℤ) * pairsWide 380 evenTabLitP19N22 +
      (gramNodeWeight 19 23 : ℤ) * pairsWide 380 evenTabLitP19N23 +
      (gramNodeWeight 19 24 : ℤ) * pairsWide 380 evenTabLitP19N24 +
      (gramNodeWeight 19 25 : ℤ) * pairsWide 380 evenTabLitP19N25 +
      (gramNodeWeight 19 26 : ℤ) * pairsWide 380 evenTabLitP19N26 +
      (gramNodeWeight 19 27 : ℤ) * pairsWide 380 evenTabLitP19N27 +
      (gramNodeWeight 19 28 : ℤ) * pairsWide 380 evenTabLitP19N28 +
      (gramNodeWeight 19 29 : ℤ) * pairsWide 380 evenTabLitP19N29 +
      (gramNodeWeight 19 30 : ℤ) * pairsWide 380 evenTabLitP19N30 +
      (gramNodeWeight 19 31 : ℤ) * pairsWide 380 evenTabLitP19N31 +
      zBias 256 380))

/-- The panel `19` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP19 : (evenTabPanelLitP19 : ℤ) = evenTabPanelSum 19 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP19N0).1, (evenTabP19N1).1, (evenTabP19N2).1, (evenTabP19N3).1,
    (evenTabP19N4).1, (evenTabP19N5).1, (evenTabP19N6).1, (evenTabP19N7).1,
    (evenTabP19N8).1, (evenTabP19N9).1, (evenTabP19N10).1, (evenTabP19N11).1,
    (evenTabP19N12).1, (evenTabP19N13).1, (evenTabP19N14).1, (evenTabP19N15).1,
    (evenTabP19N16).1, (evenTabP19N17).1, (evenTabP19N18).1, (evenTabP19N19).1,
    (evenTabP19N20).1, (evenTabP19N21).1, (evenTabP19N22).1, (evenTabP19N23).1,
    (evenTabP19N24).1, (evenTabP19N25).1, (evenTabP19N26).1, (evenTabP19N27).1,
    (evenTabP19N28).1, (evenTabP19N29).1, (evenTabP19N30).1, (evenTabP19N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
