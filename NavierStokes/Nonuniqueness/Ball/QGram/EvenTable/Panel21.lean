/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P21G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P21G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P21G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P21G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P21G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P21G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P21G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P21G3

/-!
# The even table kernel on panel `21`

The flags and the coefficient bounds of the `32` nodes of panel `21` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `21`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP21 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 21 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP21N0, evenTabFlagP21N1, evenTabFlagP21N2, evenTabFlagP21N3,
    evenTabFlagP21N4, evenTabFlagP21N5, evenTabFlagP21N6, evenTabFlagP21N7,
    evenTabFlagP21N8, evenTabFlagP21N9, evenTabFlagP21N10, evenTabFlagP21N11,
    evenTabFlagP21N12, evenTabFlagP21N13, evenTabFlagP21N14, evenTabFlagP21N15,
    evenTabFlagP21N16, evenTabFlagP21N17, evenTabFlagP21N18, evenTabFlagP21N19,
    evenTabFlagP21N20, evenTabFlagP21N21, evenTabFlagP21N22, evenTabFlagP21N23,
    evenTabFlagP21N24, evenTabFlagP21N25, evenTabFlagP21N26, evenTabFlagP21N27,
    evenTabFlagP21N28, evenTabFlagP21N29, evenTabFlagP21N30, evenTabFlagP21N31]

/-- At all `32` nodes of panel `21`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP21 : ∀ i < 32, evenTabAbsOk 21 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP21N0).2, (evenTabP21N1).2, (evenTabP21N2).2, (evenTabP21N3).2,
    (evenTabP21N4).2, (evenTabP21N5).2, (evenTabP21N6).2, (evenTabP21N7).2,
    (evenTabP21N8).2, (evenTabP21N9).2, (evenTabP21N10).2, (evenTabP21N11).2,
    (evenTabP21N12).2, (evenTabP21N13).2, (evenTabP21N14).2, (evenTabP21N15).2,
    (evenTabP21N16).2, (evenTabP21N17).2, (evenTabP21N18).2, (evenTabP21N19).2,
    (evenTabP21N20).2, (evenTabP21N21).2, (evenTabP21N22).2, (evenTabP21N23).2,
    (evenTabP21N24).2, (evenTabP21N25).2, (evenTabP21N26).2, (evenTabP21N27).2,
    (evenTabP21N28).2, (evenTabP21N29).2, (evenTabP21N30).2, (evenTabP21N31).2]

/-- The pair rows of the `32` nodes of panel `21` with the node weights, plus the bias. -/
def evenTabPanelLitP21 : ℕ := precomputed% 12160 0x07e3e82f7b55fd9f
  computed_nat% (Int.toNat (
      (gramNodeWeight 21 0 : ℤ) * pairsWide 380 evenTabLitP21N0 +
      (gramNodeWeight 21 1 : ℤ) * pairsWide 380 evenTabLitP21N1 +
      (gramNodeWeight 21 2 : ℤ) * pairsWide 380 evenTabLitP21N2 +
      (gramNodeWeight 21 3 : ℤ) * pairsWide 380 evenTabLitP21N3 +
      (gramNodeWeight 21 4 : ℤ) * pairsWide 380 evenTabLitP21N4 +
      (gramNodeWeight 21 5 : ℤ) * pairsWide 380 evenTabLitP21N5 +
      (gramNodeWeight 21 6 : ℤ) * pairsWide 380 evenTabLitP21N6 +
      (gramNodeWeight 21 7 : ℤ) * pairsWide 380 evenTabLitP21N7 +
      (gramNodeWeight 21 8 : ℤ) * pairsWide 380 evenTabLitP21N8 +
      (gramNodeWeight 21 9 : ℤ) * pairsWide 380 evenTabLitP21N9 +
      (gramNodeWeight 21 10 : ℤ) * pairsWide 380 evenTabLitP21N10 +
      (gramNodeWeight 21 11 : ℤ) * pairsWide 380 evenTabLitP21N11 +
      (gramNodeWeight 21 12 : ℤ) * pairsWide 380 evenTabLitP21N12 +
      (gramNodeWeight 21 13 : ℤ) * pairsWide 380 evenTabLitP21N13 +
      (gramNodeWeight 21 14 : ℤ) * pairsWide 380 evenTabLitP21N14 +
      (gramNodeWeight 21 15 : ℤ) * pairsWide 380 evenTabLitP21N15 +
      (gramNodeWeight 21 16 : ℤ) * pairsWide 380 evenTabLitP21N16 +
      (gramNodeWeight 21 17 : ℤ) * pairsWide 380 evenTabLitP21N17 +
      (gramNodeWeight 21 18 : ℤ) * pairsWide 380 evenTabLitP21N18 +
      (gramNodeWeight 21 19 : ℤ) * pairsWide 380 evenTabLitP21N19 +
      (gramNodeWeight 21 20 : ℤ) * pairsWide 380 evenTabLitP21N20 +
      (gramNodeWeight 21 21 : ℤ) * pairsWide 380 evenTabLitP21N21 +
      (gramNodeWeight 21 22 : ℤ) * pairsWide 380 evenTabLitP21N22 +
      (gramNodeWeight 21 23 : ℤ) * pairsWide 380 evenTabLitP21N23 +
      (gramNodeWeight 21 24 : ℤ) * pairsWide 380 evenTabLitP21N24 +
      (gramNodeWeight 21 25 : ℤ) * pairsWide 380 evenTabLitP21N25 +
      (gramNodeWeight 21 26 : ℤ) * pairsWide 380 evenTabLitP21N26 +
      (gramNodeWeight 21 27 : ℤ) * pairsWide 380 evenTabLitP21N27 +
      (gramNodeWeight 21 28 : ℤ) * pairsWide 380 evenTabLitP21N28 +
      (gramNodeWeight 21 29 : ℤ) * pairsWide 380 evenTabLitP21N29 +
      (gramNodeWeight 21 30 : ℤ) * pairsWide 380 evenTabLitP21N30 +
      (gramNodeWeight 21 31 : ℤ) * pairsWide 380 evenTabLitP21N31 +
      zBias 256 380))

/-- The panel `21` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP21 : (evenTabPanelLitP21 : ℤ) = evenTabPanelSum 21 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP21N0).1, (evenTabP21N1).1, (evenTabP21N2).1, (evenTabP21N3).1,
    (evenTabP21N4).1, (evenTabP21N5).1, (evenTabP21N6).1, (evenTabP21N7).1,
    (evenTabP21N8).1, (evenTabP21N9).1, (evenTabP21N10).1, (evenTabP21N11).1,
    (evenTabP21N12).1, (evenTabP21N13).1, (evenTabP21N14).1, (evenTabP21N15).1,
    (evenTabP21N16).1, (evenTabP21N17).1, (evenTabP21N18).1, (evenTabP21N19).1,
    (evenTabP21N20).1, (evenTabP21N21).1, (evenTabP21N22).1, (evenTabP21N23).1,
    (evenTabP21N24).1, (evenTabP21N25).1, (evenTabP21N26).1, (evenTabP21N27).1,
    (evenTabP21N28).1, (evenTabP21N29).1, (evenTabP21N30).1, (evenTabP21N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
