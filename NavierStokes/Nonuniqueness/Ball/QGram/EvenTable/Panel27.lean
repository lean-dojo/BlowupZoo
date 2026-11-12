/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P27G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P27G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P27G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P27G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P27G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P27G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P27G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P27G3

/-!
# The even table kernel on panel `27`

The flags and the coefficient bounds of the `32` nodes of panel `27` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `27`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP27 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 27 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP27N0, evenTabFlagP27N1, evenTabFlagP27N2, evenTabFlagP27N3,
    evenTabFlagP27N4, evenTabFlagP27N5, evenTabFlagP27N6, evenTabFlagP27N7,
    evenTabFlagP27N8, evenTabFlagP27N9, evenTabFlagP27N10, evenTabFlagP27N11,
    evenTabFlagP27N12, evenTabFlagP27N13, evenTabFlagP27N14, evenTabFlagP27N15,
    evenTabFlagP27N16, evenTabFlagP27N17, evenTabFlagP27N18, evenTabFlagP27N19,
    evenTabFlagP27N20, evenTabFlagP27N21, evenTabFlagP27N22, evenTabFlagP27N23,
    evenTabFlagP27N24, evenTabFlagP27N25, evenTabFlagP27N26, evenTabFlagP27N27,
    evenTabFlagP27N28, evenTabFlagP27N29, evenTabFlagP27N30, evenTabFlagP27N31]

/-- At all `32` nodes of panel `27`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP27 : ∀ i < 32, evenTabAbsOk 27 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP27N0).2, (evenTabP27N1).2, (evenTabP27N2).2, (evenTabP27N3).2,
    (evenTabP27N4).2, (evenTabP27N5).2, (evenTabP27N6).2, (evenTabP27N7).2,
    (evenTabP27N8).2, (evenTabP27N9).2, (evenTabP27N10).2, (evenTabP27N11).2,
    (evenTabP27N12).2, (evenTabP27N13).2, (evenTabP27N14).2, (evenTabP27N15).2,
    (evenTabP27N16).2, (evenTabP27N17).2, (evenTabP27N18).2, (evenTabP27N19).2,
    (evenTabP27N20).2, (evenTabP27N21).2, (evenTabP27N22).2, (evenTabP27N23).2,
    (evenTabP27N24).2, (evenTabP27N25).2, (evenTabP27N26).2, (evenTabP27N27).2,
    (evenTabP27N28).2, (evenTabP27N29).2, (evenTabP27N30).2, (evenTabP27N31).2]

/-- The pair rows of the `32` nodes of panel `27` with the node weights, plus the bias. -/
def evenTabPanelLitP27 : ℕ := precomputed% 12160 0x0d8d72be6970b966
  computed_nat% (Int.toNat (
      (gramNodeWeight 27 0 : ℤ) * pairsWide 380 evenTabLitP27N0 +
      (gramNodeWeight 27 1 : ℤ) * pairsWide 380 evenTabLitP27N1 +
      (gramNodeWeight 27 2 : ℤ) * pairsWide 380 evenTabLitP27N2 +
      (gramNodeWeight 27 3 : ℤ) * pairsWide 380 evenTabLitP27N3 +
      (gramNodeWeight 27 4 : ℤ) * pairsWide 380 evenTabLitP27N4 +
      (gramNodeWeight 27 5 : ℤ) * pairsWide 380 evenTabLitP27N5 +
      (gramNodeWeight 27 6 : ℤ) * pairsWide 380 evenTabLitP27N6 +
      (gramNodeWeight 27 7 : ℤ) * pairsWide 380 evenTabLitP27N7 +
      (gramNodeWeight 27 8 : ℤ) * pairsWide 380 evenTabLitP27N8 +
      (gramNodeWeight 27 9 : ℤ) * pairsWide 380 evenTabLitP27N9 +
      (gramNodeWeight 27 10 : ℤ) * pairsWide 380 evenTabLitP27N10 +
      (gramNodeWeight 27 11 : ℤ) * pairsWide 380 evenTabLitP27N11 +
      (gramNodeWeight 27 12 : ℤ) * pairsWide 380 evenTabLitP27N12 +
      (gramNodeWeight 27 13 : ℤ) * pairsWide 380 evenTabLitP27N13 +
      (gramNodeWeight 27 14 : ℤ) * pairsWide 380 evenTabLitP27N14 +
      (gramNodeWeight 27 15 : ℤ) * pairsWide 380 evenTabLitP27N15 +
      (gramNodeWeight 27 16 : ℤ) * pairsWide 380 evenTabLitP27N16 +
      (gramNodeWeight 27 17 : ℤ) * pairsWide 380 evenTabLitP27N17 +
      (gramNodeWeight 27 18 : ℤ) * pairsWide 380 evenTabLitP27N18 +
      (gramNodeWeight 27 19 : ℤ) * pairsWide 380 evenTabLitP27N19 +
      (gramNodeWeight 27 20 : ℤ) * pairsWide 380 evenTabLitP27N20 +
      (gramNodeWeight 27 21 : ℤ) * pairsWide 380 evenTabLitP27N21 +
      (gramNodeWeight 27 22 : ℤ) * pairsWide 380 evenTabLitP27N22 +
      (gramNodeWeight 27 23 : ℤ) * pairsWide 380 evenTabLitP27N23 +
      (gramNodeWeight 27 24 : ℤ) * pairsWide 380 evenTabLitP27N24 +
      (gramNodeWeight 27 25 : ℤ) * pairsWide 380 evenTabLitP27N25 +
      (gramNodeWeight 27 26 : ℤ) * pairsWide 380 evenTabLitP27N26 +
      (gramNodeWeight 27 27 : ℤ) * pairsWide 380 evenTabLitP27N27 +
      (gramNodeWeight 27 28 : ℤ) * pairsWide 380 evenTabLitP27N28 +
      (gramNodeWeight 27 29 : ℤ) * pairsWide 380 evenTabLitP27N29 +
      (gramNodeWeight 27 30 : ℤ) * pairsWide 380 evenTabLitP27N30 +
      (gramNodeWeight 27 31 : ℤ) * pairsWide 380 evenTabLitP27N31 +
      zBias 256 380))

/-- The panel `27` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP27 : (evenTabPanelLitP27 : ℤ) = evenTabPanelSum 27 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP27N0).1, (evenTabP27N1).1, (evenTabP27N2).1, (evenTabP27N3).1,
    (evenTabP27N4).1, (evenTabP27N5).1, (evenTabP27N6).1, (evenTabP27N7).1,
    (evenTabP27N8).1, (evenTabP27N9).1, (evenTabP27N10).1, (evenTabP27N11).1,
    (evenTabP27N12).1, (evenTabP27N13).1, (evenTabP27N14).1, (evenTabP27N15).1,
    (evenTabP27N16).1, (evenTabP27N17).1, (evenTabP27N18).1, (evenTabP27N19).1,
    (evenTabP27N20).1, (evenTabP27N21).1, (evenTabP27N22).1, (evenTabP27N23).1,
    (evenTabP27N24).1, (evenTabP27N25).1, (evenTabP27N26).1, (evenTabP27N27).1,
    (evenTabP27N28).1, (evenTabP27N29).1, (evenTabP27N30).1, (evenTabP27N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
