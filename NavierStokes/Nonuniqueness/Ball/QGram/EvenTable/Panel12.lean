/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P12G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P12G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P12G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P12G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P12G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P12G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P12G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P12G3

/-!
# The even table kernel on panel `12`

The flags and the coefficient bounds of the `32` nodes of panel `12` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `12`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP12 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 12 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP12N0, evenTabFlagP12N1, evenTabFlagP12N2, evenTabFlagP12N3,
    evenTabFlagP12N4, evenTabFlagP12N5, evenTabFlagP12N6, evenTabFlagP12N7,
    evenTabFlagP12N8, evenTabFlagP12N9, evenTabFlagP12N10, evenTabFlagP12N11,
    evenTabFlagP12N12, evenTabFlagP12N13, evenTabFlagP12N14, evenTabFlagP12N15,
    evenTabFlagP12N16, evenTabFlagP12N17, evenTabFlagP12N18, evenTabFlagP12N19,
    evenTabFlagP12N20, evenTabFlagP12N21, evenTabFlagP12N22, evenTabFlagP12N23,
    evenTabFlagP12N24, evenTabFlagP12N25, evenTabFlagP12N26, evenTabFlagP12N27,
    evenTabFlagP12N28, evenTabFlagP12N29, evenTabFlagP12N30, evenTabFlagP12N31]

/-- At all `32` nodes of panel `12`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP12 : ∀ i < 32, evenTabAbsOk 12 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP12N0).2, (evenTabP12N1).2, (evenTabP12N2).2, (evenTabP12N3).2,
    (evenTabP12N4).2, (evenTabP12N5).2, (evenTabP12N6).2, (evenTabP12N7).2,
    (evenTabP12N8).2, (evenTabP12N9).2, (evenTabP12N10).2, (evenTabP12N11).2,
    (evenTabP12N12).2, (evenTabP12N13).2, (evenTabP12N14).2, (evenTabP12N15).2,
    (evenTabP12N16).2, (evenTabP12N17).2, (evenTabP12N18).2, (evenTabP12N19).2,
    (evenTabP12N20).2, (evenTabP12N21).2, (evenTabP12N22).2, (evenTabP12N23).2,
    (evenTabP12N24).2, (evenTabP12N25).2, (evenTabP12N26).2, (evenTabP12N27).2,
    (evenTabP12N28).2, (evenTabP12N29).2, (evenTabP12N30).2, (evenTabP12N31).2]

/-- The pair rows of the `32` nodes of panel `12` with the node weights, plus the bias. -/
def evenTabPanelLitP12 : ℕ := precomputed% 12160 0x832bb4539a74d6aa
  computed_nat% (Int.toNat (
      (gramNodeWeight 12 0 : ℤ) * pairsWide 380 evenTabLitP12N0 +
      (gramNodeWeight 12 1 : ℤ) * pairsWide 380 evenTabLitP12N1 +
      (gramNodeWeight 12 2 : ℤ) * pairsWide 380 evenTabLitP12N2 +
      (gramNodeWeight 12 3 : ℤ) * pairsWide 380 evenTabLitP12N3 +
      (gramNodeWeight 12 4 : ℤ) * pairsWide 380 evenTabLitP12N4 +
      (gramNodeWeight 12 5 : ℤ) * pairsWide 380 evenTabLitP12N5 +
      (gramNodeWeight 12 6 : ℤ) * pairsWide 380 evenTabLitP12N6 +
      (gramNodeWeight 12 7 : ℤ) * pairsWide 380 evenTabLitP12N7 +
      (gramNodeWeight 12 8 : ℤ) * pairsWide 380 evenTabLitP12N8 +
      (gramNodeWeight 12 9 : ℤ) * pairsWide 380 evenTabLitP12N9 +
      (gramNodeWeight 12 10 : ℤ) * pairsWide 380 evenTabLitP12N10 +
      (gramNodeWeight 12 11 : ℤ) * pairsWide 380 evenTabLitP12N11 +
      (gramNodeWeight 12 12 : ℤ) * pairsWide 380 evenTabLitP12N12 +
      (gramNodeWeight 12 13 : ℤ) * pairsWide 380 evenTabLitP12N13 +
      (gramNodeWeight 12 14 : ℤ) * pairsWide 380 evenTabLitP12N14 +
      (gramNodeWeight 12 15 : ℤ) * pairsWide 380 evenTabLitP12N15 +
      (gramNodeWeight 12 16 : ℤ) * pairsWide 380 evenTabLitP12N16 +
      (gramNodeWeight 12 17 : ℤ) * pairsWide 380 evenTabLitP12N17 +
      (gramNodeWeight 12 18 : ℤ) * pairsWide 380 evenTabLitP12N18 +
      (gramNodeWeight 12 19 : ℤ) * pairsWide 380 evenTabLitP12N19 +
      (gramNodeWeight 12 20 : ℤ) * pairsWide 380 evenTabLitP12N20 +
      (gramNodeWeight 12 21 : ℤ) * pairsWide 380 evenTabLitP12N21 +
      (gramNodeWeight 12 22 : ℤ) * pairsWide 380 evenTabLitP12N22 +
      (gramNodeWeight 12 23 : ℤ) * pairsWide 380 evenTabLitP12N23 +
      (gramNodeWeight 12 24 : ℤ) * pairsWide 380 evenTabLitP12N24 +
      (gramNodeWeight 12 25 : ℤ) * pairsWide 380 evenTabLitP12N25 +
      (gramNodeWeight 12 26 : ℤ) * pairsWide 380 evenTabLitP12N26 +
      (gramNodeWeight 12 27 : ℤ) * pairsWide 380 evenTabLitP12N27 +
      (gramNodeWeight 12 28 : ℤ) * pairsWide 380 evenTabLitP12N28 +
      (gramNodeWeight 12 29 : ℤ) * pairsWide 380 evenTabLitP12N29 +
      (gramNodeWeight 12 30 : ℤ) * pairsWide 380 evenTabLitP12N30 +
      (gramNodeWeight 12 31 : ℤ) * pairsWide 380 evenTabLitP12N31 +
      zBias 256 380))

/-- The panel `12` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP12 : (evenTabPanelLitP12 : ℤ) = evenTabPanelSum 12 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP12N0).1, (evenTabP12N1).1, (evenTabP12N2).1, (evenTabP12N3).1,
    (evenTabP12N4).1, (evenTabP12N5).1, (evenTabP12N6).1, (evenTabP12N7).1,
    (evenTabP12N8).1, (evenTabP12N9).1, (evenTabP12N10).1, (evenTabP12N11).1,
    (evenTabP12N12).1, (evenTabP12N13).1, (evenTabP12N14).1, (evenTabP12N15).1,
    (evenTabP12N16).1, (evenTabP12N17).1, (evenTabP12N18).1, (evenTabP12N19).1,
    (evenTabP12N20).1, (evenTabP12N21).1, (evenTabP12N22).1, (evenTabP12N23).1,
    (evenTabP12N24).1, (evenTabP12N25).1, (evenTabP12N26).1, (evenTabP12N27).1,
    (evenTabP12N28).1, (evenTabP12N29).1, (evenTabP12N30).1, (evenTabP12N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
