/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P4G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P4G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P4G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P4G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P4G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P4G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P4G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P4G3

/-!
# The even table kernel on panel `4`

The flags and the coefficient bounds of the `32` nodes of panel `4` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `4`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP4 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 4 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP4N0, evenTabFlagP4N1, evenTabFlagP4N2, evenTabFlagP4N3,
    evenTabFlagP4N4, evenTabFlagP4N5, evenTabFlagP4N6, evenTabFlagP4N7,
    evenTabFlagP4N8, evenTabFlagP4N9, evenTabFlagP4N10, evenTabFlagP4N11,
    evenTabFlagP4N12, evenTabFlagP4N13, evenTabFlagP4N14, evenTabFlagP4N15,
    evenTabFlagP4N16, evenTabFlagP4N17, evenTabFlagP4N18, evenTabFlagP4N19,
    evenTabFlagP4N20, evenTabFlagP4N21, evenTabFlagP4N22, evenTabFlagP4N23,
    evenTabFlagP4N24, evenTabFlagP4N25, evenTabFlagP4N26, evenTabFlagP4N27,
    evenTabFlagP4N28, evenTabFlagP4N29, evenTabFlagP4N30, evenTabFlagP4N31]

/-- At all `32` nodes of panel `4`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP4 : ∀ i < 32, evenTabAbsOk 4 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP4N0).2, (evenTabP4N1).2, (evenTabP4N2).2, (evenTabP4N3).2,
    (evenTabP4N4).2, (evenTabP4N5).2, (evenTabP4N6).2, (evenTabP4N7).2,
    (evenTabP4N8).2, (evenTabP4N9).2, (evenTabP4N10).2, (evenTabP4N11).2,
    (evenTabP4N12).2, (evenTabP4N13).2, (evenTabP4N14).2, (evenTabP4N15).2,
    (evenTabP4N16).2, (evenTabP4N17).2, (evenTabP4N18).2, (evenTabP4N19).2,
    (evenTabP4N20).2, (evenTabP4N21).2, (evenTabP4N22).2, (evenTabP4N23).2,
    (evenTabP4N24).2, (evenTabP4N25).2, (evenTabP4N26).2, (evenTabP4N27).2,
    (evenTabP4N28).2, (evenTabP4N29).2, (evenTabP4N30).2, (evenTabP4N31).2]

/-- The pair rows of the `32` nodes of panel `4` with the node weights, plus the bias. -/
def evenTabPanelLitP4 : ℕ := precomputed% 12160 0xfc6dc5f9d5890d1c
  computed_nat% (Int.toNat (
      (gramNodeWeight 4 0 : ℤ) * pairsWide 380 evenTabLitP4N0 +
      (gramNodeWeight 4 1 : ℤ) * pairsWide 380 evenTabLitP4N1 +
      (gramNodeWeight 4 2 : ℤ) * pairsWide 380 evenTabLitP4N2 +
      (gramNodeWeight 4 3 : ℤ) * pairsWide 380 evenTabLitP4N3 +
      (gramNodeWeight 4 4 : ℤ) * pairsWide 380 evenTabLitP4N4 +
      (gramNodeWeight 4 5 : ℤ) * pairsWide 380 evenTabLitP4N5 +
      (gramNodeWeight 4 6 : ℤ) * pairsWide 380 evenTabLitP4N6 +
      (gramNodeWeight 4 7 : ℤ) * pairsWide 380 evenTabLitP4N7 +
      (gramNodeWeight 4 8 : ℤ) * pairsWide 380 evenTabLitP4N8 +
      (gramNodeWeight 4 9 : ℤ) * pairsWide 380 evenTabLitP4N9 +
      (gramNodeWeight 4 10 : ℤ) * pairsWide 380 evenTabLitP4N10 +
      (gramNodeWeight 4 11 : ℤ) * pairsWide 380 evenTabLitP4N11 +
      (gramNodeWeight 4 12 : ℤ) * pairsWide 380 evenTabLitP4N12 +
      (gramNodeWeight 4 13 : ℤ) * pairsWide 380 evenTabLitP4N13 +
      (gramNodeWeight 4 14 : ℤ) * pairsWide 380 evenTabLitP4N14 +
      (gramNodeWeight 4 15 : ℤ) * pairsWide 380 evenTabLitP4N15 +
      (gramNodeWeight 4 16 : ℤ) * pairsWide 380 evenTabLitP4N16 +
      (gramNodeWeight 4 17 : ℤ) * pairsWide 380 evenTabLitP4N17 +
      (gramNodeWeight 4 18 : ℤ) * pairsWide 380 evenTabLitP4N18 +
      (gramNodeWeight 4 19 : ℤ) * pairsWide 380 evenTabLitP4N19 +
      (gramNodeWeight 4 20 : ℤ) * pairsWide 380 evenTabLitP4N20 +
      (gramNodeWeight 4 21 : ℤ) * pairsWide 380 evenTabLitP4N21 +
      (gramNodeWeight 4 22 : ℤ) * pairsWide 380 evenTabLitP4N22 +
      (gramNodeWeight 4 23 : ℤ) * pairsWide 380 evenTabLitP4N23 +
      (gramNodeWeight 4 24 : ℤ) * pairsWide 380 evenTabLitP4N24 +
      (gramNodeWeight 4 25 : ℤ) * pairsWide 380 evenTabLitP4N25 +
      (gramNodeWeight 4 26 : ℤ) * pairsWide 380 evenTabLitP4N26 +
      (gramNodeWeight 4 27 : ℤ) * pairsWide 380 evenTabLitP4N27 +
      (gramNodeWeight 4 28 : ℤ) * pairsWide 380 evenTabLitP4N28 +
      (gramNodeWeight 4 29 : ℤ) * pairsWide 380 evenTabLitP4N29 +
      (gramNodeWeight 4 30 : ℤ) * pairsWide 380 evenTabLitP4N30 +
      (gramNodeWeight 4 31 : ℤ) * pairsWide 380 evenTabLitP4N31 +
      zBias 256 380))

/-- The panel `4` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP4 : (evenTabPanelLitP4 : ℤ) = evenTabPanelSum 4 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP4N0).1, (evenTabP4N1).1, (evenTabP4N2).1, (evenTabP4N3).1,
    (evenTabP4N4).1, (evenTabP4N5).1, (evenTabP4N6).1, (evenTabP4N7).1,
    (evenTabP4N8).1, (evenTabP4N9).1, (evenTabP4N10).1, (evenTabP4N11).1,
    (evenTabP4N12).1, (evenTabP4N13).1, (evenTabP4N14).1, (evenTabP4N15).1,
    (evenTabP4N16).1, (evenTabP4N17).1, (evenTabP4N18).1, (evenTabP4N19).1,
    (evenTabP4N20).1, (evenTabP4N21).1, (evenTabP4N22).1, (evenTabP4N23).1,
    (evenTabP4N24).1, (evenTabP4N25).1, (evenTabP4N26).1, (evenTabP4N27).1,
    (evenTabP4N28).1, (evenTabP4N29).1, (evenTabP4N30).1, (evenTabP4N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
