/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P37G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P37G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P37G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P37G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P37G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P37G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P37G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P37G3

/-!
# The even table kernel on panel `37`

The flags and the coefficient bounds of the `32` nodes of panel `37` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `37`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP37 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 37 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP37N0, evenTabFlagP37N1, evenTabFlagP37N2, evenTabFlagP37N3,
    evenTabFlagP37N4, evenTabFlagP37N5, evenTabFlagP37N6, evenTabFlagP37N7,
    evenTabFlagP37N8, evenTabFlagP37N9, evenTabFlagP37N10, evenTabFlagP37N11,
    evenTabFlagP37N12, evenTabFlagP37N13, evenTabFlagP37N14, evenTabFlagP37N15,
    evenTabFlagP37N16, evenTabFlagP37N17, evenTabFlagP37N18, evenTabFlagP37N19,
    evenTabFlagP37N20, evenTabFlagP37N21, evenTabFlagP37N22, evenTabFlagP37N23,
    evenTabFlagP37N24, evenTabFlagP37N25, evenTabFlagP37N26, evenTabFlagP37N27,
    evenTabFlagP37N28, evenTabFlagP37N29, evenTabFlagP37N30, evenTabFlagP37N31]

/-- At all `32` nodes of panel `37`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP37 : ∀ i < 32, evenTabAbsOk 37 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP37N0).2, (evenTabP37N1).2, (evenTabP37N2).2, (evenTabP37N3).2,
    (evenTabP37N4).2, (evenTabP37N5).2, (evenTabP37N6).2, (evenTabP37N7).2,
    (evenTabP37N8).2, (evenTabP37N9).2, (evenTabP37N10).2, (evenTabP37N11).2,
    (evenTabP37N12).2, (evenTabP37N13).2, (evenTabP37N14).2, (evenTabP37N15).2,
    (evenTabP37N16).2, (evenTabP37N17).2, (evenTabP37N18).2, (evenTabP37N19).2,
    (evenTabP37N20).2, (evenTabP37N21).2, (evenTabP37N22).2, (evenTabP37N23).2,
    (evenTabP37N24).2, (evenTabP37N25).2, (evenTabP37N26).2, (evenTabP37N27).2,
    (evenTabP37N28).2, (evenTabP37N29).2, (evenTabP37N30).2, (evenTabP37N31).2]

/-- The pair rows of the `32` nodes of panel `37` with the node weights, plus the bias. -/
def evenTabPanelLitP37 : ℕ := precomputed% 12160 0x60945f698301fbfa
  computed_nat% (Int.toNat (
      (gramNodeWeight 37 0 : ℤ) * pairsWide 380 evenTabLitP37N0 +
      (gramNodeWeight 37 1 : ℤ) * pairsWide 380 evenTabLitP37N1 +
      (gramNodeWeight 37 2 : ℤ) * pairsWide 380 evenTabLitP37N2 +
      (gramNodeWeight 37 3 : ℤ) * pairsWide 380 evenTabLitP37N3 +
      (gramNodeWeight 37 4 : ℤ) * pairsWide 380 evenTabLitP37N4 +
      (gramNodeWeight 37 5 : ℤ) * pairsWide 380 evenTabLitP37N5 +
      (gramNodeWeight 37 6 : ℤ) * pairsWide 380 evenTabLitP37N6 +
      (gramNodeWeight 37 7 : ℤ) * pairsWide 380 evenTabLitP37N7 +
      (gramNodeWeight 37 8 : ℤ) * pairsWide 380 evenTabLitP37N8 +
      (gramNodeWeight 37 9 : ℤ) * pairsWide 380 evenTabLitP37N9 +
      (gramNodeWeight 37 10 : ℤ) * pairsWide 380 evenTabLitP37N10 +
      (gramNodeWeight 37 11 : ℤ) * pairsWide 380 evenTabLitP37N11 +
      (gramNodeWeight 37 12 : ℤ) * pairsWide 380 evenTabLitP37N12 +
      (gramNodeWeight 37 13 : ℤ) * pairsWide 380 evenTabLitP37N13 +
      (gramNodeWeight 37 14 : ℤ) * pairsWide 380 evenTabLitP37N14 +
      (gramNodeWeight 37 15 : ℤ) * pairsWide 380 evenTabLitP37N15 +
      (gramNodeWeight 37 16 : ℤ) * pairsWide 380 evenTabLitP37N16 +
      (gramNodeWeight 37 17 : ℤ) * pairsWide 380 evenTabLitP37N17 +
      (gramNodeWeight 37 18 : ℤ) * pairsWide 380 evenTabLitP37N18 +
      (gramNodeWeight 37 19 : ℤ) * pairsWide 380 evenTabLitP37N19 +
      (gramNodeWeight 37 20 : ℤ) * pairsWide 380 evenTabLitP37N20 +
      (gramNodeWeight 37 21 : ℤ) * pairsWide 380 evenTabLitP37N21 +
      (gramNodeWeight 37 22 : ℤ) * pairsWide 380 evenTabLitP37N22 +
      (gramNodeWeight 37 23 : ℤ) * pairsWide 380 evenTabLitP37N23 +
      (gramNodeWeight 37 24 : ℤ) * pairsWide 380 evenTabLitP37N24 +
      (gramNodeWeight 37 25 : ℤ) * pairsWide 380 evenTabLitP37N25 +
      (gramNodeWeight 37 26 : ℤ) * pairsWide 380 evenTabLitP37N26 +
      (gramNodeWeight 37 27 : ℤ) * pairsWide 380 evenTabLitP37N27 +
      (gramNodeWeight 37 28 : ℤ) * pairsWide 380 evenTabLitP37N28 +
      (gramNodeWeight 37 29 : ℤ) * pairsWide 380 evenTabLitP37N29 +
      (gramNodeWeight 37 30 : ℤ) * pairsWide 380 evenTabLitP37N30 +
      (gramNodeWeight 37 31 : ℤ) * pairsWide 380 evenTabLitP37N31 +
      zBias 256 380))

/-- The panel `37` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP37 : (evenTabPanelLitP37 : ℤ) = evenTabPanelSum 37 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP37N0).1, (evenTabP37N1).1, (evenTabP37N2).1, (evenTabP37N3).1,
    (evenTabP37N4).1, (evenTabP37N5).1, (evenTabP37N6).1, (evenTabP37N7).1,
    (evenTabP37N8).1, (evenTabP37N9).1, (evenTabP37N10).1, (evenTabP37N11).1,
    (evenTabP37N12).1, (evenTabP37N13).1, (evenTabP37N14).1, (evenTabP37N15).1,
    (evenTabP37N16).1, (evenTabP37N17).1, (evenTabP37N18).1, (evenTabP37N19).1,
    (evenTabP37N20).1, (evenTabP37N21).1, (evenTabP37N22).1, (evenTabP37N23).1,
    (evenTabP37N24).1, (evenTabP37N25).1, (evenTabP37N26).1, (evenTabP37N27).1,
    (evenTabP37N28).1, (evenTabP37N29).1, (evenTabP37N30).1, (evenTabP37N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
