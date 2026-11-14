/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P14G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P14G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P14G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P14G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P14G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P14G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P14G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P14G3

/-!
# The even table kernel on panel `14`

The flags and the coefficient bounds of the `32` nodes of panel `14` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `14`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP14 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 14 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP14N0, evenTabFlagP14N1, evenTabFlagP14N2, evenTabFlagP14N3,
    evenTabFlagP14N4, evenTabFlagP14N5, evenTabFlagP14N6, evenTabFlagP14N7,
    evenTabFlagP14N8, evenTabFlagP14N9, evenTabFlagP14N10, evenTabFlagP14N11,
    evenTabFlagP14N12, evenTabFlagP14N13, evenTabFlagP14N14, evenTabFlagP14N15,
    evenTabFlagP14N16, evenTabFlagP14N17, evenTabFlagP14N18, evenTabFlagP14N19,
    evenTabFlagP14N20, evenTabFlagP14N21, evenTabFlagP14N22, evenTabFlagP14N23,
    evenTabFlagP14N24, evenTabFlagP14N25, evenTabFlagP14N26, evenTabFlagP14N27,
    evenTabFlagP14N28, evenTabFlagP14N29, evenTabFlagP14N30, evenTabFlagP14N31]

/-- At all `32` nodes of panel `14`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP14 : ∀ i < 32, evenTabAbsOk 14 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP14N0).2, (evenTabP14N1).2, (evenTabP14N2).2, (evenTabP14N3).2,
    (evenTabP14N4).2, (evenTabP14N5).2, (evenTabP14N6).2, (evenTabP14N7).2,
    (evenTabP14N8).2, (evenTabP14N9).2, (evenTabP14N10).2, (evenTabP14N11).2,
    (evenTabP14N12).2, (evenTabP14N13).2, (evenTabP14N14).2, (evenTabP14N15).2,
    (evenTabP14N16).2, (evenTabP14N17).2, (evenTabP14N18).2, (evenTabP14N19).2,
    (evenTabP14N20).2, (evenTabP14N21).2, (evenTabP14N22).2, (evenTabP14N23).2,
    (evenTabP14N24).2, (evenTabP14N25).2, (evenTabP14N26).2, (evenTabP14N27).2,
    (evenTabP14N28).2, (evenTabP14N29).2, (evenTabP14N30).2, (evenTabP14N31).2]

/-- The pair rows of the `32` nodes of panel `14` with the node weights, plus the bias. -/
def evenTabPanelLitP14 : ℕ := precomputed% 12160 0x4ac55d0cd99b1726
  computed_nat% (Int.toNat (
      (gramNodeWeight 14 0 : ℤ) * pairsWide 380 evenTabLitP14N0 +
      (gramNodeWeight 14 1 : ℤ) * pairsWide 380 evenTabLitP14N1 +
      (gramNodeWeight 14 2 : ℤ) * pairsWide 380 evenTabLitP14N2 +
      (gramNodeWeight 14 3 : ℤ) * pairsWide 380 evenTabLitP14N3 +
      (gramNodeWeight 14 4 : ℤ) * pairsWide 380 evenTabLitP14N4 +
      (gramNodeWeight 14 5 : ℤ) * pairsWide 380 evenTabLitP14N5 +
      (gramNodeWeight 14 6 : ℤ) * pairsWide 380 evenTabLitP14N6 +
      (gramNodeWeight 14 7 : ℤ) * pairsWide 380 evenTabLitP14N7 +
      (gramNodeWeight 14 8 : ℤ) * pairsWide 380 evenTabLitP14N8 +
      (gramNodeWeight 14 9 : ℤ) * pairsWide 380 evenTabLitP14N9 +
      (gramNodeWeight 14 10 : ℤ) * pairsWide 380 evenTabLitP14N10 +
      (gramNodeWeight 14 11 : ℤ) * pairsWide 380 evenTabLitP14N11 +
      (gramNodeWeight 14 12 : ℤ) * pairsWide 380 evenTabLitP14N12 +
      (gramNodeWeight 14 13 : ℤ) * pairsWide 380 evenTabLitP14N13 +
      (gramNodeWeight 14 14 : ℤ) * pairsWide 380 evenTabLitP14N14 +
      (gramNodeWeight 14 15 : ℤ) * pairsWide 380 evenTabLitP14N15 +
      (gramNodeWeight 14 16 : ℤ) * pairsWide 380 evenTabLitP14N16 +
      (gramNodeWeight 14 17 : ℤ) * pairsWide 380 evenTabLitP14N17 +
      (gramNodeWeight 14 18 : ℤ) * pairsWide 380 evenTabLitP14N18 +
      (gramNodeWeight 14 19 : ℤ) * pairsWide 380 evenTabLitP14N19 +
      (gramNodeWeight 14 20 : ℤ) * pairsWide 380 evenTabLitP14N20 +
      (gramNodeWeight 14 21 : ℤ) * pairsWide 380 evenTabLitP14N21 +
      (gramNodeWeight 14 22 : ℤ) * pairsWide 380 evenTabLitP14N22 +
      (gramNodeWeight 14 23 : ℤ) * pairsWide 380 evenTabLitP14N23 +
      (gramNodeWeight 14 24 : ℤ) * pairsWide 380 evenTabLitP14N24 +
      (gramNodeWeight 14 25 : ℤ) * pairsWide 380 evenTabLitP14N25 +
      (gramNodeWeight 14 26 : ℤ) * pairsWide 380 evenTabLitP14N26 +
      (gramNodeWeight 14 27 : ℤ) * pairsWide 380 evenTabLitP14N27 +
      (gramNodeWeight 14 28 : ℤ) * pairsWide 380 evenTabLitP14N28 +
      (gramNodeWeight 14 29 : ℤ) * pairsWide 380 evenTabLitP14N29 +
      (gramNodeWeight 14 30 : ℤ) * pairsWide 380 evenTabLitP14N30 +
      (gramNodeWeight 14 31 : ℤ) * pairsWide 380 evenTabLitP14N31 +
      zBias 256 380))

/-- The panel `14` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP14 : (evenTabPanelLitP14 : ℤ) = evenTabPanelSum 14 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP14N0).1, (evenTabP14N1).1, (evenTabP14N2).1, (evenTabP14N3).1,
    (evenTabP14N4).1, (evenTabP14N5).1, (evenTabP14N6).1, (evenTabP14N7).1,
    (evenTabP14N8).1, (evenTabP14N9).1, (evenTabP14N10).1, (evenTabP14N11).1,
    (evenTabP14N12).1, (evenTabP14N13).1, (evenTabP14N14).1, (evenTabP14N15).1,
    (evenTabP14N16).1, (evenTabP14N17).1, (evenTabP14N18).1, (evenTabP14N19).1,
    (evenTabP14N20).1, (evenTabP14N21).1, (evenTabP14N22).1, (evenTabP14N23).1,
    (evenTabP14N24).1, (evenTabP14N25).1, (evenTabP14N26).1, (evenTabP14N27).1,
    (evenTabP14N28).1, (evenTabP14N29).1, (evenTabP14N30).1, (evenTabP14N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
