/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P26G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P26G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P26G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P26G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P26G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P26G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P26G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P26G3

/-!
# The even table kernel on panel `26`

The flags and the coefficient bounds of the `32` nodes of panel `26` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `26`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP26 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 26 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP26N0, evenTabFlagP26N1, evenTabFlagP26N2, evenTabFlagP26N3,
    evenTabFlagP26N4, evenTabFlagP26N5, evenTabFlagP26N6, evenTabFlagP26N7,
    evenTabFlagP26N8, evenTabFlagP26N9, evenTabFlagP26N10, evenTabFlagP26N11,
    evenTabFlagP26N12, evenTabFlagP26N13, evenTabFlagP26N14, evenTabFlagP26N15,
    evenTabFlagP26N16, evenTabFlagP26N17, evenTabFlagP26N18, evenTabFlagP26N19,
    evenTabFlagP26N20, evenTabFlagP26N21, evenTabFlagP26N22, evenTabFlagP26N23,
    evenTabFlagP26N24, evenTabFlagP26N25, evenTabFlagP26N26, evenTabFlagP26N27,
    evenTabFlagP26N28, evenTabFlagP26N29, evenTabFlagP26N30, evenTabFlagP26N31]

/-- At all `32` nodes of panel `26`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP26 : ∀ i < 32, evenTabAbsOk 26 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP26N0).2, (evenTabP26N1).2, (evenTabP26N2).2, (evenTabP26N3).2,
    (evenTabP26N4).2, (evenTabP26N5).2, (evenTabP26N6).2, (evenTabP26N7).2,
    (evenTabP26N8).2, (evenTabP26N9).2, (evenTabP26N10).2, (evenTabP26N11).2,
    (evenTabP26N12).2, (evenTabP26N13).2, (evenTabP26N14).2, (evenTabP26N15).2,
    (evenTabP26N16).2, (evenTabP26N17).2, (evenTabP26N18).2, (evenTabP26N19).2,
    (evenTabP26N20).2, (evenTabP26N21).2, (evenTabP26N22).2, (evenTabP26N23).2,
    (evenTabP26N24).2, (evenTabP26N25).2, (evenTabP26N26).2, (evenTabP26N27).2,
    (evenTabP26N28).2, (evenTabP26N29).2, (evenTabP26N30).2, (evenTabP26N31).2]

/-- The pair rows of the `32` nodes of panel `26` with the node weights, plus the bias. -/
def evenTabPanelLitP26 : ℕ := precomputed% 12160 0xab06cb257c494c61
  computed_nat% (Int.toNat (
      (gramNodeWeight 26 0 : ℤ) * pairsWide 380 evenTabLitP26N0 +
      (gramNodeWeight 26 1 : ℤ) * pairsWide 380 evenTabLitP26N1 +
      (gramNodeWeight 26 2 : ℤ) * pairsWide 380 evenTabLitP26N2 +
      (gramNodeWeight 26 3 : ℤ) * pairsWide 380 evenTabLitP26N3 +
      (gramNodeWeight 26 4 : ℤ) * pairsWide 380 evenTabLitP26N4 +
      (gramNodeWeight 26 5 : ℤ) * pairsWide 380 evenTabLitP26N5 +
      (gramNodeWeight 26 6 : ℤ) * pairsWide 380 evenTabLitP26N6 +
      (gramNodeWeight 26 7 : ℤ) * pairsWide 380 evenTabLitP26N7 +
      (gramNodeWeight 26 8 : ℤ) * pairsWide 380 evenTabLitP26N8 +
      (gramNodeWeight 26 9 : ℤ) * pairsWide 380 evenTabLitP26N9 +
      (gramNodeWeight 26 10 : ℤ) * pairsWide 380 evenTabLitP26N10 +
      (gramNodeWeight 26 11 : ℤ) * pairsWide 380 evenTabLitP26N11 +
      (gramNodeWeight 26 12 : ℤ) * pairsWide 380 evenTabLitP26N12 +
      (gramNodeWeight 26 13 : ℤ) * pairsWide 380 evenTabLitP26N13 +
      (gramNodeWeight 26 14 : ℤ) * pairsWide 380 evenTabLitP26N14 +
      (gramNodeWeight 26 15 : ℤ) * pairsWide 380 evenTabLitP26N15 +
      (gramNodeWeight 26 16 : ℤ) * pairsWide 380 evenTabLitP26N16 +
      (gramNodeWeight 26 17 : ℤ) * pairsWide 380 evenTabLitP26N17 +
      (gramNodeWeight 26 18 : ℤ) * pairsWide 380 evenTabLitP26N18 +
      (gramNodeWeight 26 19 : ℤ) * pairsWide 380 evenTabLitP26N19 +
      (gramNodeWeight 26 20 : ℤ) * pairsWide 380 evenTabLitP26N20 +
      (gramNodeWeight 26 21 : ℤ) * pairsWide 380 evenTabLitP26N21 +
      (gramNodeWeight 26 22 : ℤ) * pairsWide 380 evenTabLitP26N22 +
      (gramNodeWeight 26 23 : ℤ) * pairsWide 380 evenTabLitP26N23 +
      (gramNodeWeight 26 24 : ℤ) * pairsWide 380 evenTabLitP26N24 +
      (gramNodeWeight 26 25 : ℤ) * pairsWide 380 evenTabLitP26N25 +
      (gramNodeWeight 26 26 : ℤ) * pairsWide 380 evenTabLitP26N26 +
      (gramNodeWeight 26 27 : ℤ) * pairsWide 380 evenTabLitP26N27 +
      (gramNodeWeight 26 28 : ℤ) * pairsWide 380 evenTabLitP26N28 +
      (gramNodeWeight 26 29 : ℤ) * pairsWide 380 evenTabLitP26N29 +
      (gramNodeWeight 26 30 : ℤ) * pairsWide 380 evenTabLitP26N30 +
      (gramNodeWeight 26 31 : ℤ) * pairsWide 380 evenTabLitP26N31 +
      zBias 256 380))

/-- The panel `26` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP26 : (evenTabPanelLitP26 : ℤ) = evenTabPanelSum 26 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP26N0).1, (evenTabP26N1).1, (evenTabP26N2).1, (evenTabP26N3).1,
    (evenTabP26N4).1, (evenTabP26N5).1, (evenTabP26N6).1, (evenTabP26N7).1,
    (evenTabP26N8).1, (evenTabP26N9).1, (evenTabP26N10).1, (evenTabP26N11).1,
    (evenTabP26N12).1, (evenTabP26N13).1, (evenTabP26N14).1, (evenTabP26N15).1,
    (evenTabP26N16).1, (evenTabP26N17).1, (evenTabP26N18).1, (evenTabP26N19).1,
    (evenTabP26N20).1, (evenTabP26N21).1, (evenTabP26N22).1, (evenTabP26N23).1,
    (evenTabP26N24).1, (evenTabP26N25).1, (evenTabP26N26).1, (evenTabP26N27).1,
    (evenTabP26N28).1, (evenTabP26N29).1, (evenTabP26N30).1, (evenTabP26N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
