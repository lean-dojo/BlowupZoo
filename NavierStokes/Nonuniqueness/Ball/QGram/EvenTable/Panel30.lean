/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P30G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P30G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P30G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P30G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P30G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P30G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P30G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P30G3

/-!
# The even table kernel on panel `30`

The flags and the coefficient bounds of the `32` nodes of panel `30` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `30`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP30 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 30 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP30N0, evenTabFlagP30N1, evenTabFlagP30N2, evenTabFlagP30N3,
    evenTabFlagP30N4, evenTabFlagP30N5, evenTabFlagP30N6, evenTabFlagP30N7,
    evenTabFlagP30N8, evenTabFlagP30N9, evenTabFlagP30N10, evenTabFlagP30N11,
    evenTabFlagP30N12, evenTabFlagP30N13, evenTabFlagP30N14, evenTabFlagP30N15,
    evenTabFlagP30N16, evenTabFlagP30N17, evenTabFlagP30N18, evenTabFlagP30N19,
    evenTabFlagP30N20, evenTabFlagP30N21, evenTabFlagP30N22, evenTabFlagP30N23,
    evenTabFlagP30N24, evenTabFlagP30N25, evenTabFlagP30N26, evenTabFlagP30N27,
    evenTabFlagP30N28, evenTabFlagP30N29, evenTabFlagP30N30, evenTabFlagP30N31]

/-- At all `32` nodes of panel `30`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP30 : ∀ i < 32, evenTabAbsOk 30 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP30N0).2, (evenTabP30N1).2, (evenTabP30N2).2, (evenTabP30N3).2,
    (evenTabP30N4).2, (evenTabP30N5).2, (evenTabP30N6).2, (evenTabP30N7).2,
    (evenTabP30N8).2, (evenTabP30N9).2, (evenTabP30N10).2, (evenTabP30N11).2,
    (evenTabP30N12).2, (evenTabP30N13).2, (evenTabP30N14).2, (evenTabP30N15).2,
    (evenTabP30N16).2, (evenTabP30N17).2, (evenTabP30N18).2, (evenTabP30N19).2,
    (evenTabP30N20).2, (evenTabP30N21).2, (evenTabP30N22).2, (evenTabP30N23).2,
    (evenTabP30N24).2, (evenTabP30N25).2, (evenTabP30N26).2, (evenTabP30N27).2,
    (evenTabP30N28).2, (evenTabP30N29).2, (evenTabP30N30).2, (evenTabP30N31).2]

/-- The pair rows of the `32` nodes of panel `30` with the node weights, plus the bias. -/
def evenTabPanelLitP30 : ℕ := precomputed% 12160 0x74baff6eb79995c6
  computed_nat% (Int.toNat (
      (gramNodeWeight 30 0 : ℤ) * pairsWide 380 evenTabLitP30N0 +
      (gramNodeWeight 30 1 : ℤ) * pairsWide 380 evenTabLitP30N1 +
      (gramNodeWeight 30 2 : ℤ) * pairsWide 380 evenTabLitP30N2 +
      (gramNodeWeight 30 3 : ℤ) * pairsWide 380 evenTabLitP30N3 +
      (gramNodeWeight 30 4 : ℤ) * pairsWide 380 evenTabLitP30N4 +
      (gramNodeWeight 30 5 : ℤ) * pairsWide 380 evenTabLitP30N5 +
      (gramNodeWeight 30 6 : ℤ) * pairsWide 380 evenTabLitP30N6 +
      (gramNodeWeight 30 7 : ℤ) * pairsWide 380 evenTabLitP30N7 +
      (gramNodeWeight 30 8 : ℤ) * pairsWide 380 evenTabLitP30N8 +
      (gramNodeWeight 30 9 : ℤ) * pairsWide 380 evenTabLitP30N9 +
      (gramNodeWeight 30 10 : ℤ) * pairsWide 380 evenTabLitP30N10 +
      (gramNodeWeight 30 11 : ℤ) * pairsWide 380 evenTabLitP30N11 +
      (gramNodeWeight 30 12 : ℤ) * pairsWide 380 evenTabLitP30N12 +
      (gramNodeWeight 30 13 : ℤ) * pairsWide 380 evenTabLitP30N13 +
      (gramNodeWeight 30 14 : ℤ) * pairsWide 380 evenTabLitP30N14 +
      (gramNodeWeight 30 15 : ℤ) * pairsWide 380 evenTabLitP30N15 +
      (gramNodeWeight 30 16 : ℤ) * pairsWide 380 evenTabLitP30N16 +
      (gramNodeWeight 30 17 : ℤ) * pairsWide 380 evenTabLitP30N17 +
      (gramNodeWeight 30 18 : ℤ) * pairsWide 380 evenTabLitP30N18 +
      (gramNodeWeight 30 19 : ℤ) * pairsWide 380 evenTabLitP30N19 +
      (gramNodeWeight 30 20 : ℤ) * pairsWide 380 evenTabLitP30N20 +
      (gramNodeWeight 30 21 : ℤ) * pairsWide 380 evenTabLitP30N21 +
      (gramNodeWeight 30 22 : ℤ) * pairsWide 380 evenTabLitP30N22 +
      (gramNodeWeight 30 23 : ℤ) * pairsWide 380 evenTabLitP30N23 +
      (gramNodeWeight 30 24 : ℤ) * pairsWide 380 evenTabLitP30N24 +
      (gramNodeWeight 30 25 : ℤ) * pairsWide 380 evenTabLitP30N25 +
      (gramNodeWeight 30 26 : ℤ) * pairsWide 380 evenTabLitP30N26 +
      (gramNodeWeight 30 27 : ℤ) * pairsWide 380 evenTabLitP30N27 +
      (gramNodeWeight 30 28 : ℤ) * pairsWide 380 evenTabLitP30N28 +
      (gramNodeWeight 30 29 : ℤ) * pairsWide 380 evenTabLitP30N29 +
      (gramNodeWeight 30 30 : ℤ) * pairsWide 380 evenTabLitP30N30 +
      (gramNodeWeight 30 31 : ℤ) * pairsWide 380 evenTabLitP30N31 +
      zBias 256 380))

/-- The panel `30` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP30 : (evenTabPanelLitP30 : ℤ) = evenTabPanelSum 30 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP30N0).1, (evenTabP30N1).1, (evenTabP30N2).1, (evenTabP30N3).1,
    (evenTabP30N4).1, (evenTabP30N5).1, (evenTabP30N6).1, (evenTabP30N7).1,
    (evenTabP30N8).1, (evenTabP30N9).1, (evenTabP30N10).1, (evenTabP30N11).1,
    (evenTabP30N12).1, (evenTabP30N13).1, (evenTabP30N14).1, (evenTabP30N15).1,
    (evenTabP30N16).1, (evenTabP30N17).1, (evenTabP30N18).1, (evenTabP30N19).1,
    (evenTabP30N20).1, (evenTabP30N21).1, (evenTabP30N22).1, (evenTabP30N23).1,
    (evenTabP30N24).1, (evenTabP30N25).1, (evenTabP30N26).1, (evenTabP30N27).1,
    (evenTabP30N28).1, (evenTabP30N29).1, (evenTabP30N30).1, (evenTabP30N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
