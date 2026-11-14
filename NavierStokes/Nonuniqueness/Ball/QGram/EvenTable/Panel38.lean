/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P38G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P38G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P38G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P38G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P38G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P38G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P38G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P38G3

/-!
# The even table kernel on panel `38`

The flags and the coefficient bounds of the `32` nodes of panel `38` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `38`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP38 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 38 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP38N0, evenTabFlagP38N1, evenTabFlagP38N2, evenTabFlagP38N3,
    evenTabFlagP38N4, evenTabFlagP38N5, evenTabFlagP38N6, evenTabFlagP38N7,
    evenTabFlagP38N8, evenTabFlagP38N9, evenTabFlagP38N10, evenTabFlagP38N11,
    evenTabFlagP38N12, evenTabFlagP38N13, evenTabFlagP38N14, evenTabFlagP38N15,
    evenTabFlagP38N16, evenTabFlagP38N17, evenTabFlagP38N18, evenTabFlagP38N19,
    evenTabFlagP38N20, evenTabFlagP38N21, evenTabFlagP38N22, evenTabFlagP38N23,
    evenTabFlagP38N24, evenTabFlagP38N25, evenTabFlagP38N26, evenTabFlagP38N27,
    evenTabFlagP38N28, evenTabFlagP38N29, evenTabFlagP38N30, evenTabFlagP38N31]

/-- At all `32` nodes of panel `38`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP38 : ∀ i < 32, evenTabAbsOk 38 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP38N0).2, (evenTabP38N1).2, (evenTabP38N2).2, (evenTabP38N3).2,
    (evenTabP38N4).2, (evenTabP38N5).2, (evenTabP38N6).2, (evenTabP38N7).2,
    (evenTabP38N8).2, (evenTabP38N9).2, (evenTabP38N10).2, (evenTabP38N11).2,
    (evenTabP38N12).2, (evenTabP38N13).2, (evenTabP38N14).2, (evenTabP38N15).2,
    (evenTabP38N16).2, (evenTabP38N17).2, (evenTabP38N18).2, (evenTabP38N19).2,
    (evenTabP38N20).2, (evenTabP38N21).2, (evenTabP38N22).2, (evenTabP38N23).2,
    (evenTabP38N24).2, (evenTabP38N25).2, (evenTabP38N26).2, (evenTabP38N27).2,
    (evenTabP38N28).2, (evenTabP38N29).2, (evenTabP38N30).2, (evenTabP38N31).2]

/-- The pair rows of the `32` nodes of panel `38` with the node weights, plus the bias. -/
def evenTabPanelLitP38 : ℕ := precomputed% 12160 0x3b85d05f0be6bc1b
  computed_nat% (Int.toNat (
      (gramNodeWeight 38 0 : ℤ) * pairsWide 380 evenTabLitP38N0 +
      (gramNodeWeight 38 1 : ℤ) * pairsWide 380 evenTabLitP38N1 +
      (gramNodeWeight 38 2 : ℤ) * pairsWide 380 evenTabLitP38N2 +
      (gramNodeWeight 38 3 : ℤ) * pairsWide 380 evenTabLitP38N3 +
      (gramNodeWeight 38 4 : ℤ) * pairsWide 380 evenTabLitP38N4 +
      (gramNodeWeight 38 5 : ℤ) * pairsWide 380 evenTabLitP38N5 +
      (gramNodeWeight 38 6 : ℤ) * pairsWide 380 evenTabLitP38N6 +
      (gramNodeWeight 38 7 : ℤ) * pairsWide 380 evenTabLitP38N7 +
      (gramNodeWeight 38 8 : ℤ) * pairsWide 380 evenTabLitP38N8 +
      (gramNodeWeight 38 9 : ℤ) * pairsWide 380 evenTabLitP38N9 +
      (gramNodeWeight 38 10 : ℤ) * pairsWide 380 evenTabLitP38N10 +
      (gramNodeWeight 38 11 : ℤ) * pairsWide 380 evenTabLitP38N11 +
      (gramNodeWeight 38 12 : ℤ) * pairsWide 380 evenTabLitP38N12 +
      (gramNodeWeight 38 13 : ℤ) * pairsWide 380 evenTabLitP38N13 +
      (gramNodeWeight 38 14 : ℤ) * pairsWide 380 evenTabLitP38N14 +
      (gramNodeWeight 38 15 : ℤ) * pairsWide 380 evenTabLitP38N15 +
      (gramNodeWeight 38 16 : ℤ) * pairsWide 380 evenTabLitP38N16 +
      (gramNodeWeight 38 17 : ℤ) * pairsWide 380 evenTabLitP38N17 +
      (gramNodeWeight 38 18 : ℤ) * pairsWide 380 evenTabLitP38N18 +
      (gramNodeWeight 38 19 : ℤ) * pairsWide 380 evenTabLitP38N19 +
      (gramNodeWeight 38 20 : ℤ) * pairsWide 380 evenTabLitP38N20 +
      (gramNodeWeight 38 21 : ℤ) * pairsWide 380 evenTabLitP38N21 +
      (gramNodeWeight 38 22 : ℤ) * pairsWide 380 evenTabLitP38N22 +
      (gramNodeWeight 38 23 : ℤ) * pairsWide 380 evenTabLitP38N23 +
      (gramNodeWeight 38 24 : ℤ) * pairsWide 380 evenTabLitP38N24 +
      (gramNodeWeight 38 25 : ℤ) * pairsWide 380 evenTabLitP38N25 +
      (gramNodeWeight 38 26 : ℤ) * pairsWide 380 evenTabLitP38N26 +
      (gramNodeWeight 38 27 : ℤ) * pairsWide 380 evenTabLitP38N27 +
      (gramNodeWeight 38 28 : ℤ) * pairsWide 380 evenTabLitP38N28 +
      (gramNodeWeight 38 29 : ℤ) * pairsWide 380 evenTabLitP38N29 +
      (gramNodeWeight 38 30 : ℤ) * pairsWide 380 evenTabLitP38N30 +
      (gramNodeWeight 38 31 : ℤ) * pairsWide 380 evenTabLitP38N31 +
      zBias 256 380))

/-- The panel `38` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP38 : (evenTabPanelLitP38 : ℤ) = evenTabPanelSum 38 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP38N0).1, (evenTabP38N1).1, (evenTabP38N2).1, (evenTabP38N3).1,
    (evenTabP38N4).1, (evenTabP38N5).1, (evenTabP38N6).1, (evenTabP38N7).1,
    (evenTabP38N8).1, (evenTabP38N9).1, (evenTabP38N10).1, (evenTabP38N11).1,
    (evenTabP38N12).1, (evenTabP38N13).1, (evenTabP38N14).1, (evenTabP38N15).1,
    (evenTabP38N16).1, (evenTabP38N17).1, (evenTabP38N18).1, (evenTabP38N19).1,
    (evenTabP38N20).1, (evenTabP38N21).1, (evenTabP38N22).1, (evenTabP38N23).1,
    (evenTabP38N24).1, (evenTabP38N25).1, (evenTabP38N26).1, (evenTabP38N27).1,
    (evenTabP38N28).1, (evenTabP38N29).1, (evenTabP38N30).1, (evenTabP38N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
