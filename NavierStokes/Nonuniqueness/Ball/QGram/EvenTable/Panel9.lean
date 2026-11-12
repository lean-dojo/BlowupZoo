/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P9G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P9G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P9G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P9G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P9G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P9G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P9G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P9G3

/-!
# The even table kernel on panel `9`

The flags and the coefficient bounds of the `32` nodes of panel `9` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `9`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP9 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 9 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP9N0, evenTabFlagP9N1, evenTabFlagP9N2, evenTabFlagP9N3,
    evenTabFlagP9N4, evenTabFlagP9N5, evenTabFlagP9N6, evenTabFlagP9N7,
    evenTabFlagP9N8, evenTabFlagP9N9, evenTabFlagP9N10, evenTabFlagP9N11,
    evenTabFlagP9N12, evenTabFlagP9N13, evenTabFlagP9N14, evenTabFlagP9N15,
    evenTabFlagP9N16, evenTabFlagP9N17, evenTabFlagP9N18, evenTabFlagP9N19,
    evenTabFlagP9N20, evenTabFlagP9N21, evenTabFlagP9N22, evenTabFlagP9N23,
    evenTabFlagP9N24, evenTabFlagP9N25, evenTabFlagP9N26, evenTabFlagP9N27,
    evenTabFlagP9N28, evenTabFlagP9N29, evenTabFlagP9N30, evenTabFlagP9N31]

/-- At all `32` nodes of panel `9`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP9 : ∀ i < 32, evenTabAbsOk 9 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP9N0).2, (evenTabP9N1).2, (evenTabP9N2).2, (evenTabP9N3).2,
    (evenTabP9N4).2, (evenTabP9N5).2, (evenTabP9N6).2, (evenTabP9N7).2,
    (evenTabP9N8).2, (evenTabP9N9).2, (evenTabP9N10).2, (evenTabP9N11).2,
    (evenTabP9N12).2, (evenTabP9N13).2, (evenTabP9N14).2, (evenTabP9N15).2,
    (evenTabP9N16).2, (evenTabP9N17).2, (evenTabP9N18).2, (evenTabP9N19).2,
    (evenTabP9N20).2, (evenTabP9N21).2, (evenTabP9N22).2, (evenTabP9N23).2,
    (evenTabP9N24).2, (evenTabP9N25).2, (evenTabP9N26).2, (evenTabP9N27).2,
    (evenTabP9N28).2, (evenTabP9N29).2, (evenTabP9N30).2, (evenTabP9N31).2]

/-- The pair rows of the `32` nodes of panel `9` with the node weights, plus the bias. -/
def evenTabPanelLitP9 : ℕ := precomputed% 12160 0x189c9c7048ad2019
  computed_nat% (Int.toNat (
      (gramNodeWeight 9 0 : ℤ) * pairsWide 380 evenTabLitP9N0 +
      (gramNodeWeight 9 1 : ℤ) * pairsWide 380 evenTabLitP9N1 +
      (gramNodeWeight 9 2 : ℤ) * pairsWide 380 evenTabLitP9N2 +
      (gramNodeWeight 9 3 : ℤ) * pairsWide 380 evenTabLitP9N3 +
      (gramNodeWeight 9 4 : ℤ) * pairsWide 380 evenTabLitP9N4 +
      (gramNodeWeight 9 5 : ℤ) * pairsWide 380 evenTabLitP9N5 +
      (gramNodeWeight 9 6 : ℤ) * pairsWide 380 evenTabLitP9N6 +
      (gramNodeWeight 9 7 : ℤ) * pairsWide 380 evenTabLitP9N7 +
      (gramNodeWeight 9 8 : ℤ) * pairsWide 380 evenTabLitP9N8 +
      (gramNodeWeight 9 9 : ℤ) * pairsWide 380 evenTabLitP9N9 +
      (gramNodeWeight 9 10 : ℤ) * pairsWide 380 evenTabLitP9N10 +
      (gramNodeWeight 9 11 : ℤ) * pairsWide 380 evenTabLitP9N11 +
      (gramNodeWeight 9 12 : ℤ) * pairsWide 380 evenTabLitP9N12 +
      (gramNodeWeight 9 13 : ℤ) * pairsWide 380 evenTabLitP9N13 +
      (gramNodeWeight 9 14 : ℤ) * pairsWide 380 evenTabLitP9N14 +
      (gramNodeWeight 9 15 : ℤ) * pairsWide 380 evenTabLitP9N15 +
      (gramNodeWeight 9 16 : ℤ) * pairsWide 380 evenTabLitP9N16 +
      (gramNodeWeight 9 17 : ℤ) * pairsWide 380 evenTabLitP9N17 +
      (gramNodeWeight 9 18 : ℤ) * pairsWide 380 evenTabLitP9N18 +
      (gramNodeWeight 9 19 : ℤ) * pairsWide 380 evenTabLitP9N19 +
      (gramNodeWeight 9 20 : ℤ) * pairsWide 380 evenTabLitP9N20 +
      (gramNodeWeight 9 21 : ℤ) * pairsWide 380 evenTabLitP9N21 +
      (gramNodeWeight 9 22 : ℤ) * pairsWide 380 evenTabLitP9N22 +
      (gramNodeWeight 9 23 : ℤ) * pairsWide 380 evenTabLitP9N23 +
      (gramNodeWeight 9 24 : ℤ) * pairsWide 380 evenTabLitP9N24 +
      (gramNodeWeight 9 25 : ℤ) * pairsWide 380 evenTabLitP9N25 +
      (gramNodeWeight 9 26 : ℤ) * pairsWide 380 evenTabLitP9N26 +
      (gramNodeWeight 9 27 : ℤ) * pairsWide 380 evenTabLitP9N27 +
      (gramNodeWeight 9 28 : ℤ) * pairsWide 380 evenTabLitP9N28 +
      (gramNodeWeight 9 29 : ℤ) * pairsWide 380 evenTabLitP9N29 +
      (gramNodeWeight 9 30 : ℤ) * pairsWide 380 evenTabLitP9N30 +
      (gramNodeWeight 9 31 : ℤ) * pairsWide 380 evenTabLitP9N31 +
      zBias 256 380))

/-- The panel `9` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP9 : (evenTabPanelLitP9 : ℤ) = evenTabPanelSum 9 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP9N0).1, (evenTabP9N1).1, (evenTabP9N2).1, (evenTabP9N3).1,
    (evenTabP9N4).1, (evenTabP9N5).1, (evenTabP9N6).1, (evenTabP9N7).1,
    (evenTabP9N8).1, (evenTabP9N9).1, (evenTabP9N10).1, (evenTabP9N11).1,
    (evenTabP9N12).1, (evenTabP9N13).1, (evenTabP9N14).1, (evenTabP9N15).1,
    (evenTabP9N16).1, (evenTabP9N17).1, (evenTabP9N18).1, (evenTabP9N19).1,
    (evenTabP9N20).1, (evenTabP9N21).1, (evenTabP9N22).1, (evenTabP9N23).1,
    (evenTabP9N24).1, (evenTabP9N25).1, (evenTabP9N26).1, (evenTabP9N27).1,
    (evenTabP9N28).1, (evenTabP9N29).1, (evenTabP9N30).1, (evenTabP9N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
