/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P18G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P18G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P18G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P18G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P18G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P18G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P18G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P18G3

/-!
# The even table kernel on panel `18`

The flags and the coefficient bounds of the `32` nodes of panel `18` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `18`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP18 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 18 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP18N0, evenTabFlagP18N1, evenTabFlagP18N2, evenTabFlagP18N3,
    evenTabFlagP18N4, evenTabFlagP18N5, evenTabFlagP18N6, evenTabFlagP18N7,
    evenTabFlagP18N8, evenTabFlagP18N9, evenTabFlagP18N10, evenTabFlagP18N11,
    evenTabFlagP18N12, evenTabFlagP18N13, evenTabFlagP18N14, evenTabFlagP18N15,
    evenTabFlagP18N16, evenTabFlagP18N17, evenTabFlagP18N18, evenTabFlagP18N19,
    evenTabFlagP18N20, evenTabFlagP18N21, evenTabFlagP18N22, evenTabFlagP18N23,
    evenTabFlagP18N24, evenTabFlagP18N25, evenTabFlagP18N26, evenTabFlagP18N27,
    evenTabFlagP18N28, evenTabFlagP18N29, evenTabFlagP18N30, evenTabFlagP18N31]

/-- At all `32` nodes of panel `18`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP18 : ∀ i < 32, evenTabAbsOk 18 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP18N0).2, (evenTabP18N1).2, (evenTabP18N2).2, (evenTabP18N3).2,
    (evenTabP18N4).2, (evenTabP18N5).2, (evenTabP18N6).2, (evenTabP18N7).2,
    (evenTabP18N8).2, (evenTabP18N9).2, (evenTabP18N10).2, (evenTabP18N11).2,
    (evenTabP18N12).2, (evenTabP18N13).2, (evenTabP18N14).2, (evenTabP18N15).2,
    (evenTabP18N16).2, (evenTabP18N17).2, (evenTabP18N18).2, (evenTabP18N19).2,
    (evenTabP18N20).2, (evenTabP18N21).2, (evenTabP18N22).2, (evenTabP18N23).2,
    (evenTabP18N24).2, (evenTabP18N25).2, (evenTabP18N26).2, (evenTabP18N27).2,
    (evenTabP18N28).2, (evenTabP18N29).2, (evenTabP18N30).2, (evenTabP18N31).2]

/-- The pair rows of the `32` nodes of panel `18` with the node weights, plus the bias. -/
def evenTabPanelLitP18 : ℕ := precomputed% 12160 0x2ed87435f711aa6e
  computed_nat% (Int.toNat (
      (gramNodeWeight 18 0 : ℤ) * pairsWide 380 evenTabLitP18N0 +
      (gramNodeWeight 18 1 : ℤ) * pairsWide 380 evenTabLitP18N1 +
      (gramNodeWeight 18 2 : ℤ) * pairsWide 380 evenTabLitP18N2 +
      (gramNodeWeight 18 3 : ℤ) * pairsWide 380 evenTabLitP18N3 +
      (gramNodeWeight 18 4 : ℤ) * pairsWide 380 evenTabLitP18N4 +
      (gramNodeWeight 18 5 : ℤ) * pairsWide 380 evenTabLitP18N5 +
      (gramNodeWeight 18 6 : ℤ) * pairsWide 380 evenTabLitP18N6 +
      (gramNodeWeight 18 7 : ℤ) * pairsWide 380 evenTabLitP18N7 +
      (gramNodeWeight 18 8 : ℤ) * pairsWide 380 evenTabLitP18N8 +
      (gramNodeWeight 18 9 : ℤ) * pairsWide 380 evenTabLitP18N9 +
      (gramNodeWeight 18 10 : ℤ) * pairsWide 380 evenTabLitP18N10 +
      (gramNodeWeight 18 11 : ℤ) * pairsWide 380 evenTabLitP18N11 +
      (gramNodeWeight 18 12 : ℤ) * pairsWide 380 evenTabLitP18N12 +
      (gramNodeWeight 18 13 : ℤ) * pairsWide 380 evenTabLitP18N13 +
      (gramNodeWeight 18 14 : ℤ) * pairsWide 380 evenTabLitP18N14 +
      (gramNodeWeight 18 15 : ℤ) * pairsWide 380 evenTabLitP18N15 +
      (gramNodeWeight 18 16 : ℤ) * pairsWide 380 evenTabLitP18N16 +
      (gramNodeWeight 18 17 : ℤ) * pairsWide 380 evenTabLitP18N17 +
      (gramNodeWeight 18 18 : ℤ) * pairsWide 380 evenTabLitP18N18 +
      (gramNodeWeight 18 19 : ℤ) * pairsWide 380 evenTabLitP18N19 +
      (gramNodeWeight 18 20 : ℤ) * pairsWide 380 evenTabLitP18N20 +
      (gramNodeWeight 18 21 : ℤ) * pairsWide 380 evenTabLitP18N21 +
      (gramNodeWeight 18 22 : ℤ) * pairsWide 380 evenTabLitP18N22 +
      (gramNodeWeight 18 23 : ℤ) * pairsWide 380 evenTabLitP18N23 +
      (gramNodeWeight 18 24 : ℤ) * pairsWide 380 evenTabLitP18N24 +
      (gramNodeWeight 18 25 : ℤ) * pairsWide 380 evenTabLitP18N25 +
      (gramNodeWeight 18 26 : ℤ) * pairsWide 380 evenTabLitP18N26 +
      (gramNodeWeight 18 27 : ℤ) * pairsWide 380 evenTabLitP18N27 +
      (gramNodeWeight 18 28 : ℤ) * pairsWide 380 evenTabLitP18N28 +
      (gramNodeWeight 18 29 : ℤ) * pairsWide 380 evenTabLitP18N29 +
      (gramNodeWeight 18 30 : ℤ) * pairsWide 380 evenTabLitP18N30 +
      (gramNodeWeight 18 31 : ℤ) * pairsWide 380 evenTabLitP18N31 +
      zBias 256 380))

/-- The panel `18` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP18 : (evenTabPanelLitP18 : ℤ) = evenTabPanelSum 18 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP18N0).1, (evenTabP18N1).1, (evenTabP18N2).1, (evenTabP18N3).1,
    (evenTabP18N4).1, (evenTabP18N5).1, (evenTabP18N6).1, (evenTabP18N7).1,
    (evenTabP18N8).1, (evenTabP18N9).1, (evenTabP18N10).1, (evenTabP18N11).1,
    (evenTabP18N12).1, (evenTabP18N13).1, (evenTabP18N14).1, (evenTabP18N15).1,
    (evenTabP18N16).1, (evenTabP18N17).1, (evenTabP18N18).1, (evenTabP18N19).1,
    (evenTabP18N20).1, (evenTabP18N21).1, (evenTabP18N22).1, (evenTabP18N23).1,
    (evenTabP18N24).1, (evenTabP18N25).1, (evenTabP18N26).1, (evenTabP18N27).1,
    (evenTabP18N28).1, (evenTabP18N29).1, (evenTabP18N30).1, (evenTabP18N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
