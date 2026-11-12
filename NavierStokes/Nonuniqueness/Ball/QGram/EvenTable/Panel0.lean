/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P0G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P0G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P0G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P0G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P0G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P0G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P0G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P0G3

/-!
# The even table kernel on panel `0`

The flags and the coefficient bounds of the `32` nodes of panel `0` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `0`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP0 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 0 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP0N0, evenTabFlagP0N1, evenTabFlagP0N2, evenTabFlagP0N3,
    evenTabFlagP0N4, evenTabFlagP0N5, evenTabFlagP0N6, evenTabFlagP0N7,
    evenTabFlagP0N8, evenTabFlagP0N9, evenTabFlagP0N10, evenTabFlagP0N11,
    evenTabFlagP0N12, evenTabFlagP0N13, evenTabFlagP0N14, evenTabFlagP0N15,
    evenTabFlagP0N16, evenTabFlagP0N17, evenTabFlagP0N18, evenTabFlagP0N19,
    evenTabFlagP0N20, evenTabFlagP0N21, evenTabFlagP0N22, evenTabFlagP0N23,
    evenTabFlagP0N24, evenTabFlagP0N25, evenTabFlagP0N26, evenTabFlagP0N27,
    evenTabFlagP0N28, evenTabFlagP0N29, evenTabFlagP0N30, evenTabFlagP0N31]

/-- At all `32` nodes of panel `0`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP0 : ∀ i < 32, evenTabAbsOk 0 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP0N0).2, (evenTabP0N1).2, (evenTabP0N2).2, (evenTabP0N3).2,
    (evenTabP0N4).2, (evenTabP0N5).2, (evenTabP0N6).2, (evenTabP0N7).2,
    (evenTabP0N8).2, (evenTabP0N9).2, (evenTabP0N10).2, (evenTabP0N11).2,
    (evenTabP0N12).2, (evenTabP0N13).2, (evenTabP0N14).2, (evenTabP0N15).2,
    (evenTabP0N16).2, (evenTabP0N17).2, (evenTabP0N18).2, (evenTabP0N19).2,
    (evenTabP0N20).2, (evenTabP0N21).2, (evenTabP0N22).2, (evenTabP0N23).2,
    (evenTabP0N24).2, (evenTabP0N25).2, (evenTabP0N26).2, (evenTabP0N27).2,
    (evenTabP0N28).2, (evenTabP0N29).2, (evenTabP0N30).2, (evenTabP0N31).2]

/-- The pair rows of the `32` nodes of panel `0` with the node weights, plus the bias. -/
def evenTabPanelLitP0 : ℕ := precomputed% 12160 0x46f270675f935900
  computed_nat% (Int.toNat (
      (gramNodeWeight 0 0 : ℤ) * pairsWide 380 evenTabLitP0N0 +
      (gramNodeWeight 0 1 : ℤ) * pairsWide 380 evenTabLitP0N1 +
      (gramNodeWeight 0 2 : ℤ) * pairsWide 380 evenTabLitP0N2 +
      (gramNodeWeight 0 3 : ℤ) * pairsWide 380 evenTabLitP0N3 +
      (gramNodeWeight 0 4 : ℤ) * pairsWide 380 evenTabLitP0N4 +
      (gramNodeWeight 0 5 : ℤ) * pairsWide 380 evenTabLitP0N5 +
      (gramNodeWeight 0 6 : ℤ) * pairsWide 380 evenTabLitP0N6 +
      (gramNodeWeight 0 7 : ℤ) * pairsWide 380 evenTabLitP0N7 +
      (gramNodeWeight 0 8 : ℤ) * pairsWide 380 evenTabLitP0N8 +
      (gramNodeWeight 0 9 : ℤ) * pairsWide 380 evenTabLitP0N9 +
      (gramNodeWeight 0 10 : ℤ) * pairsWide 380 evenTabLitP0N10 +
      (gramNodeWeight 0 11 : ℤ) * pairsWide 380 evenTabLitP0N11 +
      (gramNodeWeight 0 12 : ℤ) * pairsWide 380 evenTabLitP0N12 +
      (gramNodeWeight 0 13 : ℤ) * pairsWide 380 evenTabLitP0N13 +
      (gramNodeWeight 0 14 : ℤ) * pairsWide 380 evenTabLitP0N14 +
      (gramNodeWeight 0 15 : ℤ) * pairsWide 380 evenTabLitP0N15 +
      (gramNodeWeight 0 16 : ℤ) * pairsWide 380 evenTabLitP0N16 +
      (gramNodeWeight 0 17 : ℤ) * pairsWide 380 evenTabLitP0N17 +
      (gramNodeWeight 0 18 : ℤ) * pairsWide 380 evenTabLitP0N18 +
      (gramNodeWeight 0 19 : ℤ) * pairsWide 380 evenTabLitP0N19 +
      (gramNodeWeight 0 20 : ℤ) * pairsWide 380 evenTabLitP0N20 +
      (gramNodeWeight 0 21 : ℤ) * pairsWide 380 evenTabLitP0N21 +
      (gramNodeWeight 0 22 : ℤ) * pairsWide 380 evenTabLitP0N22 +
      (gramNodeWeight 0 23 : ℤ) * pairsWide 380 evenTabLitP0N23 +
      (gramNodeWeight 0 24 : ℤ) * pairsWide 380 evenTabLitP0N24 +
      (gramNodeWeight 0 25 : ℤ) * pairsWide 380 evenTabLitP0N25 +
      (gramNodeWeight 0 26 : ℤ) * pairsWide 380 evenTabLitP0N26 +
      (gramNodeWeight 0 27 : ℤ) * pairsWide 380 evenTabLitP0N27 +
      (gramNodeWeight 0 28 : ℤ) * pairsWide 380 evenTabLitP0N28 +
      (gramNodeWeight 0 29 : ℤ) * pairsWide 380 evenTabLitP0N29 +
      (gramNodeWeight 0 30 : ℤ) * pairsWide 380 evenTabLitP0N30 +
      (gramNodeWeight 0 31 : ℤ) * pairsWide 380 evenTabLitP0N31 +
      zBias 256 380))

/-- The panel `0` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP0 : (evenTabPanelLitP0 : ℤ) = evenTabPanelSum 0 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP0N0).1, (evenTabP0N1).1, (evenTabP0N2).1, (evenTabP0N3).1,
    (evenTabP0N4).1, (evenTabP0N5).1, (evenTabP0N6).1, (evenTabP0N7).1,
    (evenTabP0N8).1, (evenTabP0N9).1, (evenTabP0N10).1, (evenTabP0N11).1,
    (evenTabP0N12).1, (evenTabP0N13).1, (evenTabP0N14).1, (evenTabP0N15).1,
    (evenTabP0N16).1, (evenTabP0N17).1, (evenTabP0N18).1, (evenTabP0N19).1,
    (evenTabP0N20).1, (evenTabP0N21).1, (evenTabP0N22).1, (evenTabP0N23).1,
    (evenTabP0N24).1, (evenTabP0N25).1, (evenTabP0N26).1, (evenTabP0N27).1,
    (evenTabP0N28).1, (evenTabP0N29).1, (evenTabP0N30).1, (evenTabP0N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
