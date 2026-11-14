/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P23G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P23G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P23G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P23G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P23G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P23G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P23G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P23G3

/-!
# The even table kernel on panel `23`

The flags and the coefficient bounds of the `32` nodes of panel `23` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `23`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP23 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 23 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP23N0, evenTabFlagP23N1, evenTabFlagP23N2, evenTabFlagP23N3,
    evenTabFlagP23N4, evenTabFlagP23N5, evenTabFlagP23N6, evenTabFlagP23N7,
    evenTabFlagP23N8, evenTabFlagP23N9, evenTabFlagP23N10, evenTabFlagP23N11,
    evenTabFlagP23N12, evenTabFlagP23N13, evenTabFlagP23N14, evenTabFlagP23N15,
    evenTabFlagP23N16, evenTabFlagP23N17, evenTabFlagP23N18, evenTabFlagP23N19,
    evenTabFlagP23N20, evenTabFlagP23N21, evenTabFlagP23N22, evenTabFlagP23N23,
    evenTabFlagP23N24, evenTabFlagP23N25, evenTabFlagP23N26, evenTabFlagP23N27,
    evenTabFlagP23N28, evenTabFlagP23N29, evenTabFlagP23N30, evenTabFlagP23N31]

/-- At all `32` nodes of panel `23`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP23 : ∀ i < 32, evenTabAbsOk 23 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP23N0).2, (evenTabP23N1).2, (evenTabP23N2).2, (evenTabP23N3).2,
    (evenTabP23N4).2, (evenTabP23N5).2, (evenTabP23N6).2, (evenTabP23N7).2,
    (evenTabP23N8).2, (evenTabP23N9).2, (evenTabP23N10).2, (evenTabP23N11).2,
    (evenTabP23N12).2, (evenTabP23N13).2, (evenTabP23N14).2, (evenTabP23N15).2,
    (evenTabP23N16).2, (evenTabP23N17).2, (evenTabP23N18).2, (evenTabP23N19).2,
    (evenTabP23N20).2, (evenTabP23N21).2, (evenTabP23N22).2, (evenTabP23N23).2,
    (evenTabP23N24).2, (evenTabP23N25).2, (evenTabP23N26).2, (evenTabP23N27).2,
    (evenTabP23N28).2, (evenTabP23N29).2, (evenTabP23N30).2, (evenTabP23N31).2]

/-- The pair rows of the `32` nodes of panel `23` with the node weights, plus the bias. -/
def evenTabPanelLitP23 : ℕ := precomputed% 12160 0xaa221cd750967112
  computed_nat% (Int.toNat (
      (gramNodeWeight 23 0 : ℤ) * pairsWide 380 evenTabLitP23N0 +
      (gramNodeWeight 23 1 : ℤ) * pairsWide 380 evenTabLitP23N1 +
      (gramNodeWeight 23 2 : ℤ) * pairsWide 380 evenTabLitP23N2 +
      (gramNodeWeight 23 3 : ℤ) * pairsWide 380 evenTabLitP23N3 +
      (gramNodeWeight 23 4 : ℤ) * pairsWide 380 evenTabLitP23N4 +
      (gramNodeWeight 23 5 : ℤ) * pairsWide 380 evenTabLitP23N5 +
      (gramNodeWeight 23 6 : ℤ) * pairsWide 380 evenTabLitP23N6 +
      (gramNodeWeight 23 7 : ℤ) * pairsWide 380 evenTabLitP23N7 +
      (gramNodeWeight 23 8 : ℤ) * pairsWide 380 evenTabLitP23N8 +
      (gramNodeWeight 23 9 : ℤ) * pairsWide 380 evenTabLitP23N9 +
      (gramNodeWeight 23 10 : ℤ) * pairsWide 380 evenTabLitP23N10 +
      (gramNodeWeight 23 11 : ℤ) * pairsWide 380 evenTabLitP23N11 +
      (gramNodeWeight 23 12 : ℤ) * pairsWide 380 evenTabLitP23N12 +
      (gramNodeWeight 23 13 : ℤ) * pairsWide 380 evenTabLitP23N13 +
      (gramNodeWeight 23 14 : ℤ) * pairsWide 380 evenTabLitP23N14 +
      (gramNodeWeight 23 15 : ℤ) * pairsWide 380 evenTabLitP23N15 +
      (gramNodeWeight 23 16 : ℤ) * pairsWide 380 evenTabLitP23N16 +
      (gramNodeWeight 23 17 : ℤ) * pairsWide 380 evenTabLitP23N17 +
      (gramNodeWeight 23 18 : ℤ) * pairsWide 380 evenTabLitP23N18 +
      (gramNodeWeight 23 19 : ℤ) * pairsWide 380 evenTabLitP23N19 +
      (gramNodeWeight 23 20 : ℤ) * pairsWide 380 evenTabLitP23N20 +
      (gramNodeWeight 23 21 : ℤ) * pairsWide 380 evenTabLitP23N21 +
      (gramNodeWeight 23 22 : ℤ) * pairsWide 380 evenTabLitP23N22 +
      (gramNodeWeight 23 23 : ℤ) * pairsWide 380 evenTabLitP23N23 +
      (gramNodeWeight 23 24 : ℤ) * pairsWide 380 evenTabLitP23N24 +
      (gramNodeWeight 23 25 : ℤ) * pairsWide 380 evenTabLitP23N25 +
      (gramNodeWeight 23 26 : ℤ) * pairsWide 380 evenTabLitP23N26 +
      (gramNodeWeight 23 27 : ℤ) * pairsWide 380 evenTabLitP23N27 +
      (gramNodeWeight 23 28 : ℤ) * pairsWide 380 evenTabLitP23N28 +
      (gramNodeWeight 23 29 : ℤ) * pairsWide 380 evenTabLitP23N29 +
      (gramNodeWeight 23 30 : ℤ) * pairsWide 380 evenTabLitP23N30 +
      (gramNodeWeight 23 31 : ℤ) * pairsWide 380 evenTabLitP23N31 +
      zBias 256 380))

/-- The panel `23` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP23 : (evenTabPanelLitP23 : ℤ) = evenTabPanelSum 23 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP23N0).1, (evenTabP23N1).1, (evenTabP23N2).1, (evenTabP23N3).1,
    (evenTabP23N4).1, (evenTabP23N5).1, (evenTabP23N6).1, (evenTabP23N7).1,
    (evenTabP23N8).1, (evenTabP23N9).1, (evenTabP23N10).1, (evenTabP23N11).1,
    (evenTabP23N12).1, (evenTabP23N13).1, (evenTabP23N14).1, (evenTabP23N15).1,
    (evenTabP23N16).1, (evenTabP23N17).1, (evenTabP23N18).1, (evenTabP23N19).1,
    (evenTabP23N20).1, (evenTabP23N21).1, (evenTabP23N22).1, (evenTabP23N23).1,
    (evenTabP23N24).1, (evenTabP23N25).1, (evenTabP23N26).1, (evenTabP23N27).1,
    (evenTabP23N28).1, (evenTabP23N29).1, (evenTabP23N30).1, (evenTabP23N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
