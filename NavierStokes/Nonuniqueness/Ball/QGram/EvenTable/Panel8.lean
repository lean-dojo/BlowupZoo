/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P8G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P8G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P8G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P8G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P8G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P8G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P8G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P8G3

/-!
# The even table kernel on panel `8`

The flags and the coefficient bounds of the `32` nodes of panel `8` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `8`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP8 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 8 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP8N0, evenTabFlagP8N1, evenTabFlagP8N2, evenTabFlagP8N3,
    evenTabFlagP8N4, evenTabFlagP8N5, evenTabFlagP8N6, evenTabFlagP8N7,
    evenTabFlagP8N8, evenTabFlagP8N9, evenTabFlagP8N10, evenTabFlagP8N11,
    evenTabFlagP8N12, evenTabFlagP8N13, evenTabFlagP8N14, evenTabFlagP8N15,
    evenTabFlagP8N16, evenTabFlagP8N17, evenTabFlagP8N18, evenTabFlagP8N19,
    evenTabFlagP8N20, evenTabFlagP8N21, evenTabFlagP8N22, evenTabFlagP8N23,
    evenTabFlagP8N24, evenTabFlagP8N25, evenTabFlagP8N26, evenTabFlagP8N27,
    evenTabFlagP8N28, evenTabFlagP8N29, evenTabFlagP8N30, evenTabFlagP8N31]

/-- At all `32` nodes of panel `8`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP8 : ∀ i < 32, evenTabAbsOk 8 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP8N0).2, (evenTabP8N1).2, (evenTabP8N2).2, (evenTabP8N3).2,
    (evenTabP8N4).2, (evenTabP8N5).2, (evenTabP8N6).2, (evenTabP8N7).2,
    (evenTabP8N8).2, (evenTabP8N9).2, (evenTabP8N10).2, (evenTabP8N11).2,
    (evenTabP8N12).2, (evenTabP8N13).2, (evenTabP8N14).2, (evenTabP8N15).2,
    (evenTabP8N16).2, (evenTabP8N17).2, (evenTabP8N18).2, (evenTabP8N19).2,
    (evenTabP8N20).2, (evenTabP8N21).2, (evenTabP8N22).2, (evenTabP8N23).2,
    (evenTabP8N24).2, (evenTabP8N25).2, (evenTabP8N26).2, (evenTabP8N27).2,
    (evenTabP8N28).2, (evenTabP8N29).2, (evenTabP8N30).2, (evenTabP8N31).2]

/-- The pair rows of the `32` nodes of panel `8` with the node weights, plus the bias. -/
def evenTabPanelLitP8 : ℕ := precomputed% 12160 0x033722b2aa4d83f5
  computed_nat% (Int.toNat (
      (gramNodeWeight 8 0 : ℤ) * pairsWide 380 evenTabLitP8N0 +
      (gramNodeWeight 8 1 : ℤ) * pairsWide 380 evenTabLitP8N1 +
      (gramNodeWeight 8 2 : ℤ) * pairsWide 380 evenTabLitP8N2 +
      (gramNodeWeight 8 3 : ℤ) * pairsWide 380 evenTabLitP8N3 +
      (gramNodeWeight 8 4 : ℤ) * pairsWide 380 evenTabLitP8N4 +
      (gramNodeWeight 8 5 : ℤ) * pairsWide 380 evenTabLitP8N5 +
      (gramNodeWeight 8 6 : ℤ) * pairsWide 380 evenTabLitP8N6 +
      (gramNodeWeight 8 7 : ℤ) * pairsWide 380 evenTabLitP8N7 +
      (gramNodeWeight 8 8 : ℤ) * pairsWide 380 evenTabLitP8N8 +
      (gramNodeWeight 8 9 : ℤ) * pairsWide 380 evenTabLitP8N9 +
      (gramNodeWeight 8 10 : ℤ) * pairsWide 380 evenTabLitP8N10 +
      (gramNodeWeight 8 11 : ℤ) * pairsWide 380 evenTabLitP8N11 +
      (gramNodeWeight 8 12 : ℤ) * pairsWide 380 evenTabLitP8N12 +
      (gramNodeWeight 8 13 : ℤ) * pairsWide 380 evenTabLitP8N13 +
      (gramNodeWeight 8 14 : ℤ) * pairsWide 380 evenTabLitP8N14 +
      (gramNodeWeight 8 15 : ℤ) * pairsWide 380 evenTabLitP8N15 +
      (gramNodeWeight 8 16 : ℤ) * pairsWide 380 evenTabLitP8N16 +
      (gramNodeWeight 8 17 : ℤ) * pairsWide 380 evenTabLitP8N17 +
      (gramNodeWeight 8 18 : ℤ) * pairsWide 380 evenTabLitP8N18 +
      (gramNodeWeight 8 19 : ℤ) * pairsWide 380 evenTabLitP8N19 +
      (gramNodeWeight 8 20 : ℤ) * pairsWide 380 evenTabLitP8N20 +
      (gramNodeWeight 8 21 : ℤ) * pairsWide 380 evenTabLitP8N21 +
      (gramNodeWeight 8 22 : ℤ) * pairsWide 380 evenTabLitP8N22 +
      (gramNodeWeight 8 23 : ℤ) * pairsWide 380 evenTabLitP8N23 +
      (gramNodeWeight 8 24 : ℤ) * pairsWide 380 evenTabLitP8N24 +
      (gramNodeWeight 8 25 : ℤ) * pairsWide 380 evenTabLitP8N25 +
      (gramNodeWeight 8 26 : ℤ) * pairsWide 380 evenTabLitP8N26 +
      (gramNodeWeight 8 27 : ℤ) * pairsWide 380 evenTabLitP8N27 +
      (gramNodeWeight 8 28 : ℤ) * pairsWide 380 evenTabLitP8N28 +
      (gramNodeWeight 8 29 : ℤ) * pairsWide 380 evenTabLitP8N29 +
      (gramNodeWeight 8 30 : ℤ) * pairsWide 380 evenTabLitP8N30 +
      (gramNodeWeight 8 31 : ℤ) * pairsWide 380 evenTabLitP8N31 +
      zBias 256 380))

/-- The panel `8` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP8 : (evenTabPanelLitP8 : ℤ) = evenTabPanelSum 8 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP8N0).1, (evenTabP8N1).1, (evenTabP8N2).1, (evenTabP8N3).1,
    (evenTabP8N4).1, (evenTabP8N5).1, (evenTabP8N6).1, (evenTabP8N7).1,
    (evenTabP8N8).1, (evenTabP8N9).1, (evenTabP8N10).1, (evenTabP8N11).1,
    (evenTabP8N12).1, (evenTabP8N13).1, (evenTabP8N14).1, (evenTabP8N15).1,
    (evenTabP8N16).1, (evenTabP8N17).1, (evenTabP8N18).1, (evenTabP8N19).1,
    (evenTabP8N20).1, (evenTabP8N21).1, (evenTabP8N22).1, (evenTabP8N23).1,
    (evenTabP8N24).1, (evenTabP8N25).1, (evenTabP8N26).1, (evenTabP8N27).1,
    (evenTabP8N28).1, (evenTabP8N29).1, (evenTabP8N30).1, (evenTabP8N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
