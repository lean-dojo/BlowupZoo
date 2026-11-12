/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P6G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P6G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P6G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P6G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P6G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P6G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P6G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P6G3

/-!
# The even table kernel on panel `6`

The flags and the coefficient bounds of the `32` nodes of panel `6` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `6`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP6 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 6 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP6N0, evenTabFlagP6N1, evenTabFlagP6N2, evenTabFlagP6N3,
    evenTabFlagP6N4, evenTabFlagP6N5, evenTabFlagP6N6, evenTabFlagP6N7,
    evenTabFlagP6N8, evenTabFlagP6N9, evenTabFlagP6N10, evenTabFlagP6N11,
    evenTabFlagP6N12, evenTabFlagP6N13, evenTabFlagP6N14, evenTabFlagP6N15,
    evenTabFlagP6N16, evenTabFlagP6N17, evenTabFlagP6N18, evenTabFlagP6N19,
    evenTabFlagP6N20, evenTabFlagP6N21, evenTabFlagP6N22, evenTabFlagP6N23,
    evenTabFlagP6N24, evenTabFlagP6N25, evenTabFlagP6N26, evenTabFlagP6N27,
    evenTabFlagP6N28, evenTabFlagP6N29, evenTabFlagP6N30, evenTabFlagP6N31]

/-- At all `32` nodes of panel `6`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP6 : ∀ i < 32, evenTabAbsOk 6 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP6N0).2, (evenTabP6N1).2, (evenTabP6N2).2, (evenTabP6N3).2,
    (evenTabP6N4).2, (evenTabP6N5).2, (evenTabP6N6).2, (evenTabP6N7).2,
    (evenTabP6N8).2, (evenTabP6N9).2, (evenTabP6N10).2, (evenTabP6N11).2,
    (evenTabP6N12).2, (evenTabP6N13).2, (evenTabP6N14).2, (evenTabP6N15).2,
    (evenTabP6N16).2, (evenTabP6N17).2, (evenTabP6N18).2, (evenTabP6N19).2,
    (evenTabP6N20).2, (evenTabP6N21).2, (evenTabP6N22).2, (evenTabP6N23).2,
    (evenTabP6N24).2, (evenTabP6N25).2, (evenTabP6N26).2, (evenTabP6N27).2,
    (evenTabP6N28).2, (evenTabP6N29).2, (evenTabP6N30).2, (evenTabP6N31).2]

/-- The pair rows of the `32` nodes of panel `6` with the node weights, plus the bias. -/
def evenTabPanelLitP6 : ℕ := precomputed% 12160 0x586fa7f4bbf9861d
  computed_nat% (Int.toNat (
      (gramNodeWeight 6 0 : ℤ) * pairsWide 380 evenTabLitP6N0 +
      (gramNodeWeight 6 1 : ℤ) * pairsWide 380 evenTabLitP6N1 +
      (gramNodeWeight 6 2 : ℤ) * pairsWide 380 evenTabLitP6N2 +
      (gramNodeWeight 6 3 : ℤ) * pairsWide 380 evenTabLitP6N3 +
      (gramNodeWeight 6 4 : ℤ) * pairsWide 380 evenTabLitP6N4 +
      (gramNodeWeight 6 5 : ℤ) * pairsWide 380 evenTabLitP6N5 +
      (gramNodeWeight 6 6 : ℤ) * pairsWide 380 evenTabLitP6N6 +
      (gramNodeWeight 6 7 : ℤ) * pairsWide 380 evenTabLitP6N7 +
      (gramNodeWeight 6 8 : ℤ) * pairsWide 380 evenTabLitP6N8 +
      (gramNodeWeight 6 9 : ℤ) * pairsWide 380 evenTabLitP6N9 +
      (gramNodeWeight 6 10 : ℤ) * pairsWide 380 evenTabLitP6N10 +
      (gramNodeWeight 6 11 : ℤ) * pairsWide 380 evenTabLitP6N11 +
      (gramNodeWeight 6 12 : ℤ) * pairsWide 380 evenTabLitP6N12 +
      (gramNodeWeight 6 13 : ℤ) * pairsWide 380 evenTabLitP6N13 +
      (gramNodeWeight 6 14 : ℤ) * pairsWide 380 evenTabLitP6N14 +
      (gramNodeWeight 6 15 : ℤ) * pairsWide 380 evenTabLitP6N15 +
      (gramNodeWeight 6 16 : ℤ) * pairsWide 380 evenTabLitP6N16 +
      (gramNodeWeight 6 17 : ℤ) * pairsWide 380 evenTabLitP6N17 +
      (gramNodeWeight 6 18 : ℤ) * pairsWide 380 evenTabLitP6N18 +
      (gramNodeWeight 6 19 : ℤ) * pairsWide 380 evenTabLitP6N19 +
      (gramNodeWeight 6 20 : ℤ) * pairsWide 380 evenTabLitP6N20 +
      (gramNodeWeight 6 21 : ℤ) * pairsWide 380 evenTabLitP6N21 +
      (gramNodeWeight 6 22 : ℤ) * pairsWide 380 evenTabLitP6N22 +
      (gramNodeWeight 6 23 : ℤ) * pairsWide 380 evenTabLitP6N23 +
      (gramNodeWeight 6 24 : ℤ) * pairsWide 380 evenTabLitP6N24 +
      (gramNodeWeight 6 25 : ℤ) * pairsWide 380 evenTabLitP6N25 +
      (gramNodeWeight 6 26 : ℤ) * pairsWide 380 evenTabLitP6N26 +
      (gramNodeWeight 6 27 : ℤ) * pairsWide 380 evenTabLitP6N27 +
      (gramNodeWeight 6 28 : ℤ) * pairsWide 380 evenTabLitP6N28 +
      (gramNodeWeight 6 29 : ℤ) * pairsWide 380 evenTabLitP6N29 +
      (gramNodeWeight 6 30 : ℤ) * pairsWide 380 evenTabLitP6N30 +
      (gramNodeWeight 6 31 : ℤ) * pairsWide 380 evenTabLitP6N31 +
      zBias 256 380))

/-- The panel `6` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP6 : (evenTabPanelLitP6 : ℤ) = evenTabPanelSum 6 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP6N0).1, (evenTabP6N1).1, (evenTabP6N2).1, (evenTabP6N3).1,
    (evenTabP6N4).1, (evenTabP6N5).1, (evenTabP6N6).1, (evenTabP6N7).1,
    (evenTabP6N8).1, (evenTabP6N9).1, (evenTabP6N10).1, (evenTabP6N11).1,
    (evenTabP6N12).1, (evenTabP6N13).1, (evenTabP6N14).1, (evenTabP6N15).1,
    (evenTabP6N16).1, (evenTabP6N17).1, (evenTabP6N18).1, (evenTabP6N19).1,
    (evenTabP6N20).1, (evenTabP6N21).1, (evenTabP6N22).1, (evenTabP6N23).1,
    (evenTabP6N24).1, (evenTabP6N25).1, (evenTabP6N26).1, (evenTabP6N27).1,
    (evenTabP6N28).1, (evenTabP6N29).1, (evenTabP6N30).1, (evenTabP6N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
