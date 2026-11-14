/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P39G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P39G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P39G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P39G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P39G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P39G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P39G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P39G3

/-!
# The even table kernel on panel `39`

The flags and the coefficient bounds of the `32` nodes of panel `39` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `39`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP39 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 39 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP39N0, evenTabFlagP39N1, evenTabFlagP39N2, evenTabFlagP39N3,
    evenTabFlagP39N4, evenTabFlagP39N5, evenTabFlagP39N6, evenTabFlagP39N7,
    evenTabFlagP39N8, evenTabFlagP39N9, evenTabFlagP39N10, evenTabFlagP39N11,
    evenTabFlagP39N12, evenTabFlagP39N13, evenTabFlagP39N14, evenTabFlagP39N15,
    evenTabFlagP39N16, evenTabFlagP39N17, evenTabFlagP39N18, evenTabFlagP39N19,
    evenTabFlagP39N20, evenTabFlagP39N21, evenTabFlagP39N22, evenTabFlagP39N23,
    evenTabFlagP39N24, evenTabFlagP39N25, evenTabFlagP39N26, evenTabFlagP39N27,
    evenTabFlagP39N28, evenTabFlagP39N29, evenTabFlagP39N30, evenTabFlagP39N31]

/-- At all `32` nodes of panel `39`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP39 : ∀ i < 32, evenTabAbsOk 39 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP39N0).2, (evenTabP39N1).2, (evenTabP39N2).2, (evenTabP39N3).2,
    (evenTabP39N4).2, (evenTabP39N5).2, (evenTabP39N6).2, (evenTabP39N7).2,
    (evenTabP39N8).2, (evenTabP39N9).2, (evenTabP39N10).2, (evenTabP39N11).2,
    (evenTabP39N12).2, (evenTabP39N13).2, (evenTabP39N14).2, (evenTabP39N15).2,
    (evenTabP39N16).2, (evenTabP39N17).2, (evenTabP39N18).2, (evenTabP39N19).2,
    (evenTabP39N20).2, (evenTabP39N21).2, (evenTabP39N22).2, (evenTabP39N23).2,
    (evenTabP39N24).2, (evenTabP39N25).2, (evenTabP39N26).2, (evenTabP39N27).2,
    (evenTabP39N28).2, (evenTabP39N29).2, (evenTabP39N30).2, (evenTabP39N31).2]

/-- The pair rows of the `32` nodes of panel `39` with the node weights, plus the bias. -/
def evenTabPanelLitP39 : ℕ := precomputed% 12160 0x5b977c88e285b9a0
  computed_nat% (Int.toNat (
      (gramNodeWeight 39 0 : ℤ) * pairsWide 380 evenTabLitP39N0 +
      (gramNodeWeight 39 1 : ℤ) * pairsWide 380 evenTabLitP39N1 +
      (gramNodeWeight 39 2 : ℤ) * pairsWide 380 evenTabLitP39N2 +
      (gramNodeWeight 39 3 : ℤ) * pairsWide 380 evenTabLitP39N3 +
      (gramNodeWeight 39 4 : ℤ) * pairsWide 380 evenTabLitP39N4 +
      (gramNodeWeight 39 5 : ℤ) * pairsWide 380 evenTabLitP39N5 +
      (gramNodeWeight 39 6 : ℤ) * pairsWide 380 evenTabLitP39N6 +
      (gramNodeWeight 39 7 : ℤ) * pairsWide 380 evenTabLitP39N7 +
      (gramNodeWeight 39 8 : ℤ) * pairsWide 380 evenTabLitP39N8 +
      (gramNodeWeight 39 9 : ℤ) * pairsWide 380 evenTabLitP39N9 +
      (gramNodeWeight 39 10 : ℤ) * pairsWide 380 evenTabLitP39N10 +
      (gramNodeWeight 39 11 : ℤ) * pairsWide 380 evenTabLitP39N11 +
      (gramNodeWeight 39 12 : ℤ) * pairsWide 380 evenTabLitP39N12 +
      (gramNodeWeight 39 13 : ℤ) * pairsWide 380 evenTabLitP39N13 +
      (gramNodeWeight 39 14 : ℤ) * pairsWide 380 evenTabLitP39N14 +
      (gramNodeWeight 39 15 : ℤ) * pairsWide 380 evenTabLitP39N15 +
      (gramNodeWeight 39 16 : ℤ) * pairsWide 380 evenTabLitP39N16 +
      (gramNodeWeight 39 17 : ℤ) * pairsWide 380 evenTabLitP39N17 +
      (gramNodeWeight 39 18 : ℤ) * pairsWide 380 evenTabLitP39N18 +
      (gramNodeWeight 39 19 : ℤ) * pairsWide 380 evenTabLitP39N19 +
      (gramNodeWeight 39 20 : ℤ) * pairsWide 380 evenTabLitP39N20 +
      (gramNodeWeight 39 21 : ℤ) * pairsWide 380 evenTabLitP39N21 +
      (gramNodeWeight 39 22 : ℤ) * pairsWide 380 evenTabLitP39N22 +
      (gramNodeWeight 39 23 : ℤ) * pairsWide 380 evenTabLitP39N23 +
      (gramNodeWeight 39 24 : ℤ) * pairsWide 380 evenTabLitP39N24 +
      (gramNodeWeight 39 25 : ℤ) * pairsWide 380 evenTabLitP39N25 +
      (gramNodeWeight 39 26 : ℤ) * pairsWide 380 evenTabLitP39N26 +
      (gramNodeWeight 39 27 : ℤ) * pairsWide 380 evenTabLitP39N27 +
      (gramNodeWeight 39 28 : ℤ) * pairsWide 380 evenTabLitP39N28 +
      (gramNodeWeight 39 29 : ℤ) * pairsWide 380 evenTabLitP39N29 +
      (gramNodeWeight 39 30 : ℤ) * pairsWide 380 evenTabLitP39N30 +
      (gramNodeWeight 39 31 : ℤ) * pairsWide 380 evenTabLitP39N31 +
      zBias 256 380))

/-- The panel `39` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP39 : (evenTabPanelLitP39 : ℤ) = evenTabPanelSum 39 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP39N0).1, (evenTabP39N1).1, (evenTabP39N2).1, (evenTabP39N3).1,
    (evenTabP39N4).1, (evenTabP39N5).1, (evenTabP39N6).1, (evenTabP39N7).1,
    (evenTabP39N8).1, (evenTabP39N9).1, (evenTabP39N10).1, (evenTabP39N11).1,
    (evenTabP39N12).1, (evenTabP39N13).1, (evenTabP39N14).1, (evenTabP39N15).1,
    (evenTabP39N16).1, (evenTabP39N17).1, (evenTabP39N18).1, (evenTabP39N19).1,
    (evenTabP39N20).1, (evenTabP39N21).1, (evenTabP39N22).1, (evenTabP39N23).1,
    (evenTabP39N24).1, (evenTabP39N25).1, (evenTabP39N26).1, (evenTabP39N27).1,
    (evenTabP39N28).1, (evenTabP39N29).1, (evenTabP39N30).1, (evenTabP39N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
