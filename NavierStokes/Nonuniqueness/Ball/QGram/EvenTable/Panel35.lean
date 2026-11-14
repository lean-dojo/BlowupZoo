/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P35G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P35G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P35G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P35G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P35G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P35G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P35G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P35G3

/-!
# The even table kernel on panel `35`

The flags and the coefficient bounds of the `32` nodes of panel `35` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `35`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP35 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 35 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP35N0, evenTabFlagP35N1, evenTabFlagP35N2, evenTabFlagP35N3,
    evenTabFlagP35N4, evenTabFlagP35N5, evenTabFlagP35N6, evenTabFlagP35N7,
    evenTabFlagP35N8, evenTabFlagP35N9, evenTabFlagP35N10, evenTabFlagP35N11,
    evenTabFlagP35N12, evenTabFlagP35N13, evenTabFlagP35N14, evenTabFlagP35N15,
    evenTabFlagP35N16, evenTabFlagP35N17, evenTabFlagP35N18, evenTabFlagP35N19,
    evenTabFlagP35N20, evenTabFlagP35N21, evenTabFlagP35N22, evenTabFlagP35N23,
    evenTabFlagP35N24, evenTabFlagP35N25, evenTabFlagP35N26, evenTabFlagP35N27,
    evenTabFlagP35N28, evenTabFlagP35N29, evenTabFlagP35N30, evenTabFlagP35N31]

/-- At all `32` nodes of panel `35`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP35 : ∀ i < 32, evenTabAbsOk 35 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP35N0).2, (evenTabP35N1).2, (evenTabP35N2).2, (evenTabP35N3).2,
    (evenTabP35N4).2, (evenTabP35N5).2, (evenTabP35N6).2, (evenTabP35N7).2,
    (evenTabP35N8).2, (evenTabP35N9).2, (evenTabP35N10).2, (evenTabP35N11).2,
    (evenTabP35N12).2, (evenTabP35N13).2, (evenTabP35N14).2, (evenTabP35N15).2,
    (evenTabP35N16).2, (evenTabP35N17).2, (evenTabP35N18).2, (evenTabP35N19).2,
    (evenTabP35N20).2, (evenTabP35N21).2, (evenTabP35N22).2, (evenTabP35N23).2,
    (evenTabP35N24).2, (evenTabP35N25).2, (evenTabP35N26).2, (evenTabP35N27).2,
    (evenTabP35N28).2, (evenTabP35N29).2, (evenTabP35N30).2, (evenTabP35N31).2]

/-- The pair rows of the `32` nodes of panel `35` with the node weights, plus the bias. -/
def evenTabPanelLitP35 : ℕ := precomputed% 12160 0x38cc90b920c706aa
  computed_nat% (Int.toNat (
      (gramNodeWeight 35 0 : ℤ) * pairsWide 380 evenTabLitP35N0 +
      (gramNodeWeight 35 1 : ℤ) * pairsWide 380 evenTabLitP35N1 +
      (gramNodeWeight 35 2 : ℤ) * pairsWide 380 evenTabLitP35N2 +
      (gramNodeWeight 35 3 : ℤ) * pairsWide 380 evenTabLitP35N3 +
      (gramNodeWeight 35 4 : ℤ) * pairsWide 380 evenTabLitP35N4 +
      (gramNodeWeight 35 5 : ℤ) * pairsWide 380 evenTabLitP35N5 +
      (gramNodeWeight 35 6 : ℤ) * pairsWide 380 evenTabLitP35N6 +
      (gramNodeWeight 35 7 : ℤ) * pairsWide 380 evenTabLitP35N7 +
      (gramNodeWeight 35 8 : ℤ) * pairsWide 380 evenTabLitP35N8 +
      (gramNodeWeight 35 9 : ℤ) * pairsWide 380 evenTabLitP35N9 +
      (gramNodeWeight 35 10 : ℤ) * pairsWide 380 evenTabLitP35N10 +
      (gramNodeWeight 35 11 : ℤ) * pairsWide 380 evenTabLitP35N11 +
      (gramNodeWeight 35 12 : ℤ) * pairsWide 380 evenTabLitP35N12 +
      (gramNodeWeight 35 13 : ℤ) * pairsWide 380 evenTabLitP35N13 +
      (gramNodeWeight 35 14 : ℤ) * pairsWide 380 evenTabLitP35N14 +
      (gramNodeWeight 35 15 : ℤ) * pairsWide 380 evenTabLitP35N15 +
      (gramNodeWeight 35 16 : ℤ) * pairsWide 380 evenTabLitP35N16 +
      (gramNodeWeight 35 17 : ℤ) * pairsWide 380 evenTabLitP35N17 +
      (gramNodeWeight 35 18 : ℤ) * pairsWide 380 evenTabLitP35N18 +
      (gramNodeWeight 35 19 : ℤ) * pairsWide 380 evenTabLitP35N19 +
      (gramNodeWeight 35 20 : ℤ) * pairsWide 380 evenTabLitP35N20 +
      (gramNodeWeight 35 21 : ℤ) * pairsWide 380 evenTabLitP35N21 +
      (gramNodeWeight 35 22 : ℤ) * pairsWide 380 evenTabLitP35N22 +
      (gramNodeWeight 35 23 : ℤ) * pairsWide 380 evenTabLitP35N23 +
      (gramNodeWeight 35 24 : ℤ) * pairsWide 380 evenTabLitP35N24 +
      (gramNodeWeight 35 25 : ℤ) * pairsWide 380 evenTabLitP35N25 +
      (gramNodeWeight 35 26 : ℤ) * pairsWide 380 evenTabLitP35N26 +
      (gramNodeWeight 35 27 : ℤ) * pairsWide 380 evenTabLitP35N27 +
      (gramNodeWeight 35 28 : ℤ) * pairsWide 380 evenTabLitP35N28 +
      (gramNodeWeight 35 29 : ℤ) * pairsWide 380 evenTabLitP35N29 +
      (gramNodeWeight 35 30 : ℤ) * pairsWide 380 evenTabLitP35N30 +
      (gramNodeWeight 35 31 : ℤ) * pairsWide 380 evenTabLitP35N31 +
      zBias 256 380))

/-- The panel `35` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP35 : (evenTabPanelLitP35 : ℤ) = evenTabPanelSum 35 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP35N0).1, (evenTabP35N1).1, (evenTabP35N2).1, (evenTabP35N3).1,
    (evenTabP35N4).1, (evenTabP35N5).1, (evenTabP35N6).1, (evenTabP35N7).1,
    (evenTabP35N8).1, (evenTabP35N9).1, (evenTabP35N10).1, (evenTabP35N11).1,
    (evenTabP35N12).1, (evenTabP35N13).1, (evenTabP35N14).1, (evenTabP35N15).1,
    (evenTabP35N16).1, (evenTabP35N17).1, (evenTabP35N18).1, (evenTabP35N19).1,
    (evenTabP35N20).1, (evenTabP35N21).1, (evenTabP35N22).1, (evenTabP35N23).1,
    (evenTabP35N24).1, (evenTabP35N25).1, (evenTabP35N26).1, (evenTabP35N27).1,
    (evenTabP35N28).1, (evenTabP35N29).1, (evenTabP35N30).1, (evenTabP35N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
