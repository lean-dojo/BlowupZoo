/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P28G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P28G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P28G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P28G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P28G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P28G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P28G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P28G3

/-!
# The even table kernel on panel `28`

The flags and the coefficient bounds of the `32` nodes of panel `28` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `28`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP28 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 28 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP28N0, evenTabFlagP28N1, evenTabFlagP28N2, evenTabFlagP28N3,
    evenTabFlagP28N4, evenTabFlagP28N5, evenTabFlagP28N6, evenTabFlagP28N7,
    evenTabFlagP28N8, evenTabFlagP28N9, evenTabFlagP28N10, evenTabFlagP28N11,
    evenTabFlagP28N12, evenTabFlagP28N13, evenTabFlagP28N14, evenTabFlagP28N15,
    evenTabFlagP28N16, evenTabFlagP28N17, evenTabFlagP28N18, evenTabFlagP28N19,
    evenTabFlagP28N20, evenTabFlagP28N21, evenTabFlagP28N22, evenTabFlagP28N23,
    evenTabFlagP28N24, evenTabFlagP28N25, evenTabFlagP28N26, evenTabFlagP28N27,
    evenTabFlagP28N28, evenTabFlagP28N29, evenTabFlagP28N30, evenTabFlagP28N31]

/-- At all `32` nodes of panel `28`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP28 : ∀ i < 32, evenTabAbsOk 28 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP28N0).2, (evenTabP28N1).2, (evenTabP28N2).2, (evenTabP28N3).2,
    (evenTabP28N4).2, (evenTabP28N5).2, (evenTabP28N6).2, (evenTabP28N7).2,
    (evenTabP28N8).2, (evenTabP28N9).2, (evenTabP28N10).2, (evenTabP28N11).2,
    (evenTabP28N12).2, (evenTabP28N13).2, (evenTabP28N14).2, (evenTabP28N15).2,
    (evenTabP28N16).2, (evenTabP28N17).2, (evenTabP28N18).2, (evenTabP28N19).2,
    (evenTabP28N20).2, (evenTabP28N21).2, (evenTabP28N22).2, (evenTabP28N23).2,
    (evenTabP28N24).2, (evenTabP28N25).2, (evenTabP28N26).2, (evenTabP28N27).2,
    (evenTabP28N28).2, (evenTabP28N29).2, (evenTabP28N30).2, (evenTabP28N31).2]

/-- The pair rows of the `32` nodes of panel `28` with the node weights, plus the bias. -/
def evenTabPanelLitP28 : ℕ := precomputed% 12160 0xa0aba6b56b89d637
  computed_nat% (Int.toNat (
      (gramNodeWeight 28 0 : ℤ) * pairsWide 380 evenTabLitP28N0 +
      (gramNodeWeight 28 1 : ℤ) * pairsWide 380 evenTabLitP28N1 +
      (gramNodeWeight 28 2 : ℤ) * pairsWide 380 evenTabLitP28N2 +
      (gramNodeWeight 28 3 : ℤ) * pairsWide 380 evenTabLitP28N3 +
      (gramNodeWeight 28 4 : ℤ) * pairsWide 380 evenTabLitP28N4 +
      (gramNodeWeight 28 5 : ℤ) * pairsWide 380 evenTabLitP28N5 +
      (gramNodeWeight 28 6 : ℤ) * pairsWide 380 evenTabLitP28N6 +
      (gramNodeWeight 28 7 : ℤ) * pairsWide 380 evenTabLitP28N7 +
      (gramNodeWeight 28 8 : ℤ) * pairsWide 380 evenTabLitP28N8 +
      (gramNodeWeight 28 9 : ℤ) * pairsWide 380 evenTabLitP28N9 +
      (gramNodeWeight 28 10 : ℤ) * pairsWide 380 evenTabLitP28N10 +
      (gramNodeWeight 28 11 : ℤ) * pairsWide 380 evenTabLitP28N11 +
      (gramNodeWeight 28 12 : ℤ) * pairsWide 380 evenTabLitP28N12 +
      (gramNodeWeight 28 13 : ℤ) * pairsWide 380 evenTabLitP28N13 +
      (gramNodeWeight 28 14 : ℤ) * pairsWide 380 evenTabLitP28N14 +
      (gramNodeWeight 28 15 : ℤ) * pairsWide 380 evenTabLitP28N15 +
      (gramNodeWeight 28 16 : ℤ) * pairsWide 380 evenTabLitP28N16 +
      (gramNodeWeight 28 17 : ℤ) * pairsWide 380 evenTabLitP28N17 +
      (gramNodeWeight 28 18 : ℤ) * pairsWide 380 evenTabLitP28N18 +
      (gramNodeWeight 28 19 : ℤ) * pairsWide 380 evenTabLitP28N19 +
      (gramNodeWeight 28 20 : ℤ) * pairsWide 380 evenTabLitP28N20 +
      (gramNodeWeight 28 21 : ℤ) * pairsWide 380 evenTabLitP28N21 +
      (gramNodeWeight 28 22 : ℤ) * pairsWide 380 evenTabLitP28N22 +
      (gramNodeWeight 28 23 : ℤ) * pairsWide 380 evenTabLitP28N23 +
      (gramNodeWeight 28 24 : ℤ) * pairsWide 380 evenTabLitP28N24 +
      (gramNodeWeight 28 25 : ℤ) * pairsWide 380 evenTabLitP28N25 +
      (gramNodeWeight 28 26 : ℤ) * pairsWide 380 evenTabLitP28N26 +
      (gramNodeWeight 28 27 : ℤ) * pairsWide 380 evenTabLitP28N27 +
      (gramNodeWeight 28 28 : ℤ) * pairsWide 380 evenTabLitP28N28 +
      (gramNodeWeight 28 29 : ℤ) * pairsWide 380 evenTabLitP28N29 +
      (gramNodeWeight 28 30 : ℤ) * pairsWide 380 evenTabLitP28N30 +
      (gramNodeWeight 28 31 : ℤ) * pairsWide 380 evenTabLitP28N31 +
      zBias 256 380))

/-- The panel `28` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP28 : (evenTabPanelLitP28 : ℤ) = evenTabPanelSum 28 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP28N0).1, (evenTabP28N1).1, (evenTabP28N2).1, (evenTabP28N3).1,
    (evenTabP28N4).1, (evenTabP28N5).1, (evenTabP28N6).1, (evenTabP28N7).1,
    (evenTabP28N8).1, (evenTabP28N9).1, (evenTabP28N10).1, (evenTabP28N11).1,
    (evenTabP28N12).1, (evenTabP28N13).1, (evenTabP28N14).1, (evenTabP28N15).1,
    (evenTabP28N16).1, (evenTabP28N17).1, (evenTabP28N18).1, (evenTabP28N19).1,
    (evenTabP28N20).1, (evenTabP28N21).1, (evenTabP28N22).1, (evenTabP28N23).1,
    (evenTabP28N24).1, (evenTabP28N25).1, (evenTabP28N26).1, (evenTabP28N27).1,
    (evenTabP28N28).1, (evenTabP28N29).1, (evenTabP28N30).1, (evenTabP28N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
