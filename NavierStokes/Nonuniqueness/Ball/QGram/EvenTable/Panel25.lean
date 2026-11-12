/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P25G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P25G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P25G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P25G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P25G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P25G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P25G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P25G3

/-!
# The even table kernel on panel `25`

The flags and the coefficient bounds of the `32` nodes of panel `25` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `25`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP25 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 25 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP25N0, evenTabFlagP25N1, evenTabFlagP25N2, evenTabFlagP25N3,
    evenTabFlagP25N4, evenTabFlagP25N5, evenTabFlagP25N6, evenTabFlagP25N7,
    evenTabFlagP25N8, evenTabFlagP25N9, evenTabFlagP25N10, evenTabFlagP25N11,
    evenTabFlagP25N12, evenTabFlagP25N13, evenTabFlagP25N14, evenTabFlagP25N15,
    evenTabFlagP25N16, evenTabFlagP25N17, evenTabFlagP25N18, evenTabFlagP25N19,
    evenTabFlagP25N20, evenTabFlagP25N21, evenTabFlagP25N22, evenTabFlagP25N23,
    evenTabFlagP25N24, evenTabFlagP25N25, evenTabFlagP25N26, evenTabFlagP25N27,
    evenTabFlagP25N28, evenTabFlagP25N29, evenTabFlagP25N30, evenTabFlagP25N31]

/-- At all `32` nodes of panel `25`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP25 : ∀ i < 32, evenTabAbsOk 25 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP25N0).2, (evenTabP25N1).2, (evenTabP25N2).2, (evenTabP25N3).2,
    (evenTabP25N4).2, (evenTabP25N5).2, (evenTabP25N6).2, (evenTabP25N7).2,
    (evenTabP25N8).2, (evenTabP25N9).2, (evenTabP25N10).2, (evenTabP25N11).2,
    (evenTabP25N12).2, (evenTabP25N13).2, (evenTabP25N14).2, (evenTabP25N15).2,
    (evenTabP25N16).2, (evenTabP25N17).2, (evenTabP25N18).2, (evenTabP25N19).2,
    (evenTabP25N20).2, (evenTabP25N21).2, (evenTabP25N22).2, (evenTabP25N23).2,
    (evenTabP25N24).2, (evenTabP25N25).2, (evenTabP25N26).2, (evenTabP25N27).2,
    (evenTabP25N28).2, (evenTabP25N29).2, (evenTabP25N30).2, (evenTabP25N31).2]

/-- The pair rows of the `32` nodes of panel `25` with the node weights, plus the bias. -/
def evenTabPanelLitP25 : ℕ := precomputed% 12160 0x39b4630a6b4f7ab0
  computed_nat% (Int.toNat (
      (gramNodeWeight 25 0 : ℤ) * pairsWide 380 evenTabLitP25N0 +
      (gramNodeWeight 25 1 : ℤ) * pairsWide 380 evenTabLitP25N1 +
      (gramNodeWeight 25 2 : ℤ) * pairsWide 380 evenTabLitP25N2 +
      (gramNodeWeight 25 3 : ℤ) * pairsWide 380 evenTabLitP25N3 +
      (gramNodeWeight 25 4 : ℤ) * pairsWide 380 evenTabLitP25N4 +
      (gramNodeWeight 25 5 : ℤ) * pairsWide 380 evenTabLitP25N5 +
      (gramNodeWeight 25 6 : ℤ) * pairsWide 380 evenTabLitP25N6 +
      (gramNodeWeight 25 7 : ℤ) * pairsWide 380 evenTabLitP25N7 +
      (gramNodeWeight 25 8 : ℤ) * pairsWide 380 evenTabLitP25N8 +
      (gramNodeWeight 25 9 : ℤ) * pairsWide 380 evenTabLitP25N9 +
      (gramNodeWeight 25 10 : ℤ) * pairsWide 380 evenTabLitP25N10 +
      (gramNodeWeight 25 11 : ℤ) * pairsWide 380 evenTabLitP25N11 +
      (gramNodeWeight 25 12 : ℤ) * pairsWide 380 evenTabLitP25N12 +
      (gramNodeWeight 25 13 : ℤ) * pairsWide 380 evenTabLitP25N13 +
      (gramNodeWeight 25 14 : ℤ) * pairsWide 380 evenTabLitP25N14 +
      (gramNodeWeight 25 15 : ℤ) * pairsWide 380 evenTabLitP25N15 +
      (gramNodeWeight 25 16 : ℤ) * pairsWide 380 evenTabLitP25N16 +
      (gramNodeWeight 25 17 : ℤ) * pairsWide 380 evenTabLitP25N17 +
      (gramNodeWeight 25 18 : ℤ) * pairsWide 380 evenTabLitP25N18 +
      (gramNodeWeight 25 19 : ℤ) * pairsWide 380 evenTabLitP25N19 +
      (gramNodeWeight 25 20 : ℤ) * pairsWide 380 evenTabLitP25N20 +
      (gramNodeWeight 25 21 : ℤ) * pairsWide 380 evenTabLitP25N21 +
      (gramNodeWeight 25 22 : ℤ) * pairsWide 380 evenTabLitP25N22 +
      (gramNodeWeight 25 23 : ℤ) * pairsWide 380 evenTabLitP25N23 +
      (gramNodeWeight 25 24 : ℤ) * pairsWide 380 evenTabLitP25N24 +
      (gramNodeWeight 25 25 : ℤ) * pairsWide 380 evenTabLitP25N25 +
      (gramNodeWeight 25 26 : ℤ) * pairsWide 380 evenTabLitP25N26 +
      (gramNodeWeight 25 27 : ℤ) * pairsWide 380 evenTabLitP25N27 +
      (gramNodeWeight 25 28 : ℤ) * pairsWide 380 evenTabLitP25N28 +
      (gramNodeWeight 25 29 : ℤ) * pairsWide 380 evenTabLitP25N29 +
      (gramNodeWeight 25 30 : ℤ) * pairsWide 380 evenTabLitP25N30 +
      (gramNodeWeight 25 31 : ℤ) * pairsWide 380 evenTabLitP25N31 +
      zBias 256 380))

/-- The panel `25` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP25 : (evenTabPanelLitP25 : ℤ) = evenTabPanelSum 25 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP25N0).1, (evenTabP25N1).1, (evenTabP25N2).1, (evenTabP25N3).1,
    (evenTabP25N4).1, (evenTabP25N5).1, (evenTabP25N6).1, (evenTabP25N7).1,
    (evenTabP25N8).1, (evenTabP25N9).1, (evenTabP25N10).1, (evenTabP25N11).1,
    (evenTabP25N12).1, (evenTabP25N13).1, (evenTabP25N14).1, (evenTabP25N15).1,
    (evenTabP25N16).1, (evenTabP25N17).1, (evenTabP25N18).1, (evenTabP25N19).1,
    (evenTabP25N20).1, (evenTabP25N21).1, (evenTabP25N22).1, (evenTabP25N23).1,
    (evenTabP25N24).1, (evenTabP25N25).1, (evenTabP25N26).1, (evenTabP25N27).1,
    (evenTabP25N28).1, (evenTabP25N29).1, (evenTabP25N30).1, (evenTabP25N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
