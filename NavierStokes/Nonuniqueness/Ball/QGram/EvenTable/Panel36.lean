/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P36G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P36G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P36G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P36G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P36G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P36G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P36G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P36G3

/-!
# The even table kernel on panel `36`

The flags and the coefficient bounds of the `32` nodes of panel `36` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `36`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP36 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 36 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP36N0, evenTabFlagP36N1, evenTabFlagP36N2, evenTabFlagP36N3,
    evenTabFlagP36N4, evenTabFlagP36N5, evenTabFlagP36N6, evenTabFlagP36N7,
    evenTabFlagP36N8, evenTabFlagP36N9, evenTabFlagP36N10, evenTabFlagP36N11,
    evenTabFlagP36N12, evenTabFlagP36N13, evenTabFlagP36N14, evenTabFlagP36N15,
    evenTabFlagP36N16, evenTabFlagP36N17, evenTabFlagP36N18, evenTabFlagP36N19,
    evenTabFlagP36N20, evenTabFlagP36N21, evenTabFlagP36N22, evenTabFlagP36N23,
    evenTabFlagP36N24, evenTabFlagP36N25, evenTabFlagP36N26, evenTabFlagP36N27,
    evenTabFlagP36N28, evenTabFlagP36N29, evenTabFlagP36N30, evenTabFlagP36N31]

/-- At all `32` nodes of panel `36`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP36 : ∀ i < 32, evenTabAbsOk 36 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP36N0).2, (evenTabP36N1).2, (evenTabP36N2).2, (evenTabP36N3).2,
    (evenTabP36N4).2, (evenTabP36N5).2, (evenTabP36N6).2, (evenTabP36N7).2,
    (evenTabP36N8).2, (evenTabP36N9).2, (evenTabP36N10).2, (evenTabP36N11).2,
    (evenTabP36N12).2, (evenTabP36N13).2, (evenTabP36N14).2, (evenTabP36N15).2,
    (evenTabP36N16).2, (evenTabP36N17).2, (evenTabP36N18).2, (evenTabP36N19).2,
    (evenTabP36N20).2, (evenTabP36N21).2, (evenTabP36N22).2, (evenTabP36N23).2,
    (evenTabP36N24).2, (evenTabP36N25).2, (evenTabP36N26).2, (evenTabP36N27).2,
    (evenTabP36N28).2, (evenTabP36N29).2, (evenTabP36N30).2, (evenTabP36N31).2]

/-- The pair rows of the `32` nodes of panel `36` with the node weights, plus the bias. -/
def evenTabPanelLitP36 : ℕ := precomputed% 12160 0x2111eb189f402a25
  computed_nat% (Int.toNat (
      (gramNodeWeight 36 0 : ℤ) * pairsWide 380 evenTabLitP36N0 +
      (gramNodeWeight 36 1 : ℤ) * pairsWide 380 evenTabLitP36N1 +
      (gramNodeWeight 36 2 : ℤ) * pairsWide 380 evenTabLitP36N2 +
      (gramNodeWeight 36 3 : ℤ) * pairsWide 380 evenTabLitP36N3 +
      (gramNodeWeight 36 4 : ℤ) * pairsWide 380 evenTabLitP36N4 +
      (gramNodeWeight 36 5 : ℤ) * pairsWide 380 evenTabLitP36N5 +
      (gramNodeWeight 36 6 : ℤ) * pairsWide 380 evenTabLitP36N6 +
      (gramNodeWeight 36 7 : ℤ) * pairsWide 380 evenTabLitP36N7 +
      (gramNodeWeight 36 8 : ℤ) * pairsWide 380 evenTabLitP36N8 +
      (gramNodeWeight 36 9 : ℤ) * pairsWide 380 evenTabLitP36N9 +
      (gramNodeWeight 36 10 : ℤ) * pairsWide 380 evenTabLitP36N10 +
      (gramNodeWeight 36 11 : ℤ) * pairsWide 380 evenTabLitP36N11 +
      (gramNodeWeight 36 12 : ℤ) * pairsWide 380 evenTabLitP36N12 +
      (gramNodeWeight 36 13 : ℤ) * pairsWide 380 evenTabLitP36N13 +
      (gramNodeWeight 36 14 : ℤ) * pairsWide 380 evenTabLitP36N14 +
      (gramNodeWeight 36 15 : ℤ) * pairsWide 380 evenTabLitP36N15 +
      (gramNodeWeight 36 16 : ℤ) * pairsWide 380 evenTabLitP36N16 +
      (gramNodeWeight 36 17 : ℤ) * pairsWide 380 evenTabLitP36N17 +
      (gramNodeWeight 36 18 : ℤ) * pairsWide 380 evenTabLitP36N18 +
      (gramNodeWeight 36 19 : ℤ) * pairsWide 380 evenTabLitP36N19 +
      (gramNodeWeight 36 20 : ℤ) * pairsWide 380 evenTabLitP36N20 +
      (gramNodeWeight 36 21 : ℤ) * pairsWide 380 evenTabLitP36N21 +
      (gramNodeWeight 36 22 : ℤ) * pairsWide 380 evenTabLitP36N22 +
      (gramNodeWeight 36 23 : ℤ) * pairsWide 380 evenTabLitP36N23 +
      (gramNodeWeight 36 24 : ℤ) * pairsWide 380 evenTabLitP36N24 +
      (gramNodeWeight 36 25 : ℤ) * pairsWide 380 evenTabLitP36N25 +
      (gramNodeWeight 36 26 : ℤ) * pairsWide 380 evenTabLitP36N26 +
      (gramNodeWeight 36 27 : ℤ) * pairsWide 380 evenTabLitP36N27 +
      (gramNodeWeight 36 28 : ℤ) * pairsWide 380 evenTabLitP36N28 +
      (gramNodeWeight 36 29 : ℤ) * pairsWide 380 evenTabLitP36N29 +
      (gramNodeWeight 36 30 : ℤ) * pairsWide 380 evenTabLitP36N30 +
      (gramNodeWeight 36 31 : ℤ) * pairsWide 380 evenTabLitP36N31 +
      zBias 256 380))

/-- The panel `36` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP36 : (evenTabPanelLitP36 : ℤ) = evenTabPanelSum 36 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP36N0).1, (evenTabP36N1).1, (evenTabP36N2).1, (evenTabP36N3).1,
    (evenTabP36N4).1, (evenTabP36N5).1, (evenTabP36N6).1, (evenTabP36N7).1,
    (evenTabP36N8).1, (evenTabP36N9).1, (evenTabP36N10).1, (evenTabP36N11).1,
    (evenTabP36N12).1, (evenTabP36N13).1, (evenTabP36N14).1, (evenTabP36N15).1,
    (evenTabP36N16).1, (evenTabP36N17).1, (evenTabP36N18).1, (evenTabP36N19).1,
    (evenTabP36N20).1, (evenTabP36N21).1, (evenTabP36N22).1, (evenTabP36N23).1,
    (evenTabP36N24).1, (evenTabP36N25).1, (evenTabP36N26).1, (evenTabP36N27).1,
    (evenTabP36N28).1, (evenTabP36N29).1, (evenTabP36N30).1, (evenTabP36N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
