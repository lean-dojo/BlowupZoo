/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P15G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P15G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P15G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P15G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P15G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P15G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P15G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P15G3

/-!
# The even table kernel on panel `15`

The flags and the coefficient bounds of the `32` nodes of panel `15` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `15`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP15 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 15 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP15N0, evenTabFlagP15N1, evenTabFlagP15N2, evenTabFlagP15N3,
    evenTabFlagP15N4, evenTabFlagP15N5, evenTabFlagP15N6, evenTabFlagP15N7,
    evenTabFlagP15N8, evenTabFlagP15N9, evenTabFlagP15N10, evenTabFlagP15N11,
    evenTabFlagP15N12, evenTabFlagP15N13, evenTabFlagP15N14, evenTabFlagP15N15,
    evenTabFlagP15N16, evenTabFlagP15N17, evenTabFlagP15N18, evenTabFlagP15N19,
    evenTabFlagP15N20, evenTabFlagP15N21, evenTabFlagP15N22, evenTabFlagP15N23,
    evenTabFlagP15N24, evenTabFlagP15N25, evenTabFlagP15N26, evenTabFlagP15N27,
    evenTabFlagP15N28, evenTabFlagP15N29, evenTabFlagP15N30, evenTabFlagP15N31]

/-- At all `32` nodes of panel `15`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP15 : ∀ i < 32, evenTabAbsOk 15 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP15N0).2, (evenTabP15N1).2, (evenTabP15N2).2, (evenTabP15N3).2,
    (evenTabP15N4).2, (evenTabP15N5).2, (evenTabP15N6).2, (evenTabP15N7).2,
    (evenTabP15N8).2, (evenTabP15N9).2, (evenTabP15N10).2, (evenTabP15N11).2,
    (evenTabP15N12).2, (evenTabP15N13).2, (evenTabP15N14).2, (evenTabP15N15).2,
    (evenTabP15N16).2, (evenTabP15N17).2, (evenTabP15N18).2, (evenTabP15N19).2,
    (evenTabP15N20).2, (evenTabP15N21).2, (evenTabP15N22).2, (evenTabP15N23).2,
    (evenTabP15N24).2, (evenTabP15N25).2, (evenTabP15N26).2, (evenTabP15N27).2,
    (evenTabP15N28).2, (evenTabP15N29).2, (evenTabP15N30).2, (evenTabP15N31).2]

/-- The pair rows of the `32` nodes of panel `15` with the node weights, plus the bias. -/
def evenTabPanelLitP15 : ℕ := precomputed% 12160 0x3b4643ee9c124173
  computed_nat% (Int.toNat (
      (gramNodeWeight 15 0 : ℤ) * pairsWide 380 evenTabLitP15N0 +
      (gramNodeWeight 15 1 : ℤ) * pairsWide 380 evenTabLitP15N1 +
      (gramNodeWeight 15 2 : ℤ) * pairsWide 380 evenTabLitP15N2 +
      (gramNodeWeight 15 3 : ℤ) * pairsWide 380 evenTabLitP15N3 +
      (gramNodeWeight 15 4 : ℤ) * pairsWide 380 evenTabLitP15N4 +
      (gramNodeWeight 15 5 : ℤ) * pairsWide 380 evenTabLitP15N5 +
      (gramNodeWeight 15 6 : ℤ) * pairsWide 380 evenTabLitP15N6 +
      (gramNodeWeight 15 7 : ℤ) * pairsWide 380 evenTabLitP15N7 +
      (gramNodeWeight 15 8 : ℤ) * pairsWide 380 evenTabLitP15N8 +
      (gramNodeWeight 15 9 : ℤ) * pairsWide 380 evenTabLitP15N9 +
      (gramNodeWeight 15 10 : ℤ) * pairsWide 380 evenTabLitP15N10 +
      (gramNodeWeight 15 11 : ℤ) * pairsWide 380 evenTabLitP15N11 +
      (gramNodeWeight 15 12 : ℤ) * pairsWide 380 evenTabLitP15N12 +
      (gramNodeWeight 15 13 : ℤ) * pairsWide 380 evenTabLitP15N13 +
      (gramNodeWeight 15 14 : ℤ) * pairsWide 380 evenTabLitP15N14 +
      (gramNodeWeight 15 15 : ℤ) * pairsWide 380 evenTabLitP15N15 +
      (gramNodeWeight 15 16 : ℤ) * pairsWide 380 evenTabLitP15N16 +
      (gramNodeWeight 15 17 : ℤ) * pairsWide 380 evenTabLitP15N17 +
      (gramNodeWeight 15 18 : ℤ) * pairsWide 380 evenTabLitP15N18 +
      (gramNodeWeight 15 19 : ℤ) * pairsWide 380 evenTabLitP15N19 +
      (gramNodeWeight 15 20 : ℤ) * pairsWide 380 evenTabLitP15N20 +
      (gramNodeWeight 15 21 : ℤ) * pairsWide 380 evenTabLitP15N21 +
      (gramNodeWeight 15 22 : ℤ) * pairsWide 380 evenTabLitP15N22 +
      (gramNodeWeight 15 23 : ℤ) * pairsWide 380 evenTabLitP15N23 +
      (gramNodeWeight 15 24 : ℤ) * pairsWide 380 evenTabLitP15N24 +
      (gramNodeWeight 15 25 : ℤ) * pairsWide 380 evenTabLitP15N25 +
      (gramNodeWeight 15 26 : ℤ) * pairsWide 380 evenTabLitP15N26 +
      (gramNodeWeight 15 27 : ℤ) * pairsWide 380 evenTabLitP15N27 +
      (gramNodeWeight 15 28 : ℤ) * pairsWide 380 evenTabLitP15N28 +
      (gramNodeWeight 15 29 : ℤ) * pairsWide 380 evenTabLitP15N29 +
      (gramNodeWeight 15 30 : ℤ) * pairsWide 380 evenTabLitP15N30 +
      (gramNodeWeight 15 31 : ℤ) * pairsWide 380 evenTabLitP15N31 +
      zBias 256 380))

/-- The panel `15` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP15 : (evenTabPanelLitP15 : ℤ) = evenTabPanelSum 15 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP15N0).1, (evenTabP15N1).1, (evenTabP15N2).1, (evenTabP15N3).1,
    (evenTabP15N4).1, (evenTabP15N5).1, (evenTabP15N6).1, (evenTabP15N7).1,
    (evenTabP15N8).1, (evenTabP15N9).1, (evenTabP15N10).1, (evenTabP15N11).1,
    (evenTabP15N12).1, (evenTabP15N13).1, (evenTabP15N14).1, (evenTabP15N15).1,
    (evenTabP15N16).1, (evenTabP15N17).1, (evenTabP15N18).1, (evenTabP15N19).1,
    (evenTabP15N20).1, (evenTabP15N21).1, (evenTabP15N22).1, (evenTabP15N23).1,
    (evenTabP15N24).1, (evenTabP15N25).1, (evenTabP15N26).1, (evenTabP15N27).1,
    (evenTabP15N28).1, (evenTabP15N29).1, (evenTabP15N30).1, (evenTabP15N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
