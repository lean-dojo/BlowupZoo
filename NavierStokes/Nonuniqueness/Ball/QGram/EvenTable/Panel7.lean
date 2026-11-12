/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P7G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P7G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P7G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P7G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P7G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P7G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P7G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P7G3

/-!
# The even table kernel on panel `7`

The flags and the coefficient bounds of the `32` nodes of panel `7` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `7`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP7 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 7 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP7N0, evenTabFlagP7N1, evenTabFlagP7N2, evenTabFlagP7N3,
    evenTabFlagP7N4, evenTabFlagP7N5, evenTabFlagP7N6, evenTabFlagP7N7,
    evenTabFlagP7N8, evenTabFlagP7N9, evenTabFlagP7N10, evenTabFlagP7N11,
    evenTabFlagP7N12, evenTabFlagP7N13, evenTabFlagP7N14, evenTabFlagP7N15,
    evenTabFlagP7N16, evenTabFlagP7N17, evenTabFlagP7N18, evenTabFlagP7N19,
    evenTabFlagP7N20, evenTabFlagP7N21, evenTabFlagP7N22, evenTabFlagP7N23,
    evenTabFlagP7N24, evenTabFlagP7N25, evenTabFlagP7N26, evenTabFlagP7N27,
    evenTabFlagP7N28, evenTabFlagP7N29, evenTabFlagP7N30, evenTabFlagP7N31]

/-- At all `32` nodes of panel `7`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP7 : ∀ i < 32, evenTabAbsOk 7 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP7N0).2, (evenTabP7N1).2, (evenTabP7N2).2, (evenTabP7N3).2,
    (evenTabP7N4).2, (evenTabP7N5).2, (evenTabP7N6).2, (evenTabP7N7).2,
    (evenTabP7N8).2, (evenTabP7N9).2, (evenTabP7N10).2, (evenTabP7N11).2,
    (evenTabP7N12).2, (evenTabP7N13).2, (evenTabP7N14).2, (evenTabP7N15).2,
    (evenTabP7N16).2, (evenTabP7N17).2, (evenTabP7N18).2, (evenTabP7N19).2,
    (evenTabP7N20).2, (evenTabP7N21).2, (evenTabP7N22).2, (evenTabP7N23).2,
    (evenTabP7N24).2, (evenTabP7N25).2, (evenTabP7N26).2, (evenTabP7N27).2,
    (evenTabP7N28).2, (evenTabP7N29).2, (evenTabP7N30).2, (evenTabP7N31).2]

/-- The pair rows of the `32` nodes of panel `7` with the node weights, plus the bias. -/
def evenTabPanelLitP7 : ℕ := precomputed% 12160 0xc0c119523aa804c7
  computed_nat% (Int.toNat (
      (gramNodeWeight 7 0 : ℤ) * pairsWide 380 evenTabLitP7N0 +
      (gramNodeWeight 7 1 : ℤ) * pairsWide 380 evenTabLitP7N1 +
      (gramNodeWeight 7 2 : ℤ) * pairsWide 380 evenTabLitP7N2 +
      (gramNodeWeight 7 3 : ℤ) * pairsWide 380 evenTabLitP7N3 +
      (gramNodeWeight 7 4 : ℤ) * pairsWide 380 evenTabLitP7N4 +
      (gramNodeWeight 7 5 : ℤ) * pairsWide 380 evenTabLitP7N5 +
      (gramNodeWeight 7 6 : ℤ) * pairsWide 380 evenTabLitP7N6 +
      (gramNodeWeight 7 7 : ℤ) * pairsWide 380 evenTabLitP7N7 +
      (gramNodeWeight 7 8 : ℤ) * pairsWide 380 evenTabLitP7N8 +
      (gramNodeWeight 7 9 : ℤ) * pairsWide 380 evenTabLitP7N9 +
      (gramNodeWeight 7 10 : ℤ) * pairsWide 380 evenTabLitP7N10 +
      (gramNodeWeight 7 11 : ℤ) * pairsWide 380 evenTabLitP7N11 +
      (gramNodeWeight 7 12 : ℤ) * pairsWide 380 evenTabLitP7N12 +
      (gramNodeWeight 7 13 : ℤ) * pairsWide 380 evenTabLitP7N13 +
      (gramNodeWeight 7 14 : ℤ) * pairsWide 380 evenTabLitP7N14 +
      (gramNodeWeight 7 15 : ℤ) * pairsWide 380 evenTabLitP7N15 +
      (gramNodeWeight 7 16 : ℤ) * pairsWide 380 evenTabLitP7N16 +
      (gramNodeWeight 7 17 : ℤ) * pairsWide 380 evenTabLitP7N17 +
      (gramNodeWeight 7 18 : ℤ) * pairsWide 380 evenTabLitP7N18 +
      (gramNodeWeight 7 19 : ℤ) * pairsWide 380 evenTabLitP7N19 +
      (gramNodeWeight 7 20 : ℤ) * pairsWide 380 evenTabLitP7N20 +
      (gramNodeWeight 7 21 : ℤ) * pairsWide 380 evenTabLitP7N21 +
      (gramNodeWeight 7 22 : ℤ) * pairsWide 380 evenTabLitP7N22 +
      (gramNodeWeight 7 23 : ℤ) * pairsWide 380 evenTabLitP7N23 +
      (gramNodeWeight 7 24 : ℤ) * pairsWide 380 evenTabLitP7N24 +
      (gramNodeWeight 7 25 : ℤ) * pairsWide 380 evenTabLitP7N25 +
      (gramNodeWeight 7 26 : ℤ) * pairsWide 380 evenTabLitP7N26 +
      (gramNodeWeight 7 27 : ℤ) * pairsWide 380 evenTabLitP7N27 +
      (gramNodeWeight 7 28 : ℤ) * pairsWide 380 evenTabLitP7N28 +
      (gramNodeWeight 7 29 : ℤ) * pairsWide 380 evenTabLitP7N29 +
      (gramNodeWeight 7 30 : ℤ) * pairsWide 380 evenTabLitP7N30 +
      (gramNodeWeight 7 31 : ℤ) * pairsWide 380 evenTabLitP7N31 +
      zBias 256 380))

/-- The panel `7` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP7 : (evenTabPanelLitP7 : ℤ) = evenTabPanelSum 7 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP7N0).1, (evenTabP7N1).1, (evenTabP7N2).1, (evenTabP7N3).1,
    (evenTabP7N4).1, (evenTabP7N5).1, (evenTabP7N6).1, (evenTabP7N7).1,
    (evenTabP7N8).1, (evenTabP7N9).1, (evenTabP7N10).1, (evenTabP7N11).1,
    (evenTabP7N12).1, (evenTabP7N13).1, (evenTabP7N14).1, (evenTabP7N15).1,
    (evenTabP7N16).1, (evenTabP7N17).1, (evenTabP7N18).1, (evenTabP7N19).1,
    (evenTabP7N20).1, (evenTabP7N21).1, (evenTabP7N22).1, (evenTabP7N23).1,
    (evenTabP7N24).1, (evenTabP7N25).1, (evenTabP7N26).1, (evenTabP7N27).1,
    (evenTabP7N28).1, (evenTabP7N29).1, (evenTabP7N30).1, (evenTabP7N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
