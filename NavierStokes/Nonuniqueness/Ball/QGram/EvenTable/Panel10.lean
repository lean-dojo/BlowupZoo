/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P10G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P10G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P10G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P10G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P10G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P10G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P10G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P10G3

/-!
# The even table kernel on panel `10`

The flags and the coefficient bounds of the `32` nodes of panel `10` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `10`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP10 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 10 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP10N0, evenTabFlagP10N1, evenTabFlagP10N2, evenTabFlagP10N3,
    evenTabFlagP10N4, evenTabFlagP10N5, evenTabFlagP10N6, evenTabFlagP10N7,
    evenTabFlagP10N8, evenTabFlagP10N9, evenTabFlagP10N10, evenTabFlagP10N11,
    evenTabFlagP10N12, evenTabFlagP10N13, evenTabFlagP10N14, evenTabFlagP10N15,
    evenTabFlagP10N16, evenTabFlagP10N17, evenTabFlagP10N18, evenTabFlagP10N19,
    evenTabFlagP10N20, evenTabFlagP10N21, evenTabFlagP10N22, evenTabFlagP10N23,
    evenTabFlagP10N24, evenTabFlagP10N25, evenTabFlagP10N26, evenTabFlagP10N27,
    evenTabFlagP10N28, evenTabFlagP10N29, evenTabFlagP10N30, evenTabFlagP10N31]

/-- At all `32` nodes of panel `10`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP10 : ∀ i < 32, evenTabAbsOk 10 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP10N0).2, (evenTabP10N1).2, (evenTabP10N2).2, (evenTabP10N3).2,
    (evenTabP10N4).2, (evenTabP10N5).2, (evenTabP10N6).2, (evenTabP10N7).2,
    (evenTabP10N8).2, (evenTabP10N9).2, (evenTabP10N10).2, (evenTabP10N11).2,
    (evenTabP10N12).2, (evenTabP10N13).2, (evenTabP10N14).2, (evenTabP10N15).2,
    (evenTabP10N16).2, (evenTabP10N17).2, (evenTabP10N18).2, (evenTabP10N19).2,
    (evenTabP10N20).2, (evenTabP10N21).2, (evenTabP10N22).2, (evenTabP10N23).2,
    (evenTabP10N24).2, (evenTabP10N25).2, (evenTabP10N26).2, (evenTabP10N27).2,
    (evenTabP10N28).2, (evenTabP10N29).2, (evenTabP10N30).2, (evenTabP10N31).2]

/-- The pair rows of the `32` nodes of panel `10` with the node weights, plus the bias. -/
def evenTabPanelLitP10 : ℕ := precomputed% 12160 0xd0212dd9f941a33e
  computed_nat% (Int.toNat (
      (gramNodeWeight 10 0 : ℤ) * pairsWide 380 evenTabLitP10N0 +
      (gramNodeWeight 10 1 : ℤ) * pairsWide 380 evenTabLitP10N1 +
      (gramNodeWeight 10 2 : ℤ) * pairsWide 380 evenTabLitP10N2 +
      (gramNodeWeight 10 3 : ℤ) * pairsWide 380 evenTabLitP10N3 +
      (gramNodeWeight 10 4 : ℤ) * pairsWide 380 evenTabLitP10N4 +
      (gramNodeWeight 10 5 : ℤ) * pairsWide 380 evenTabLitP10N5 +
      (gramNodeWeight 10 6 : ℤ) * pairsWide 380 evenTabLitP10N6 +
      (gramNodeWeight 10 7 : ℤ) * pairsWide 380 evenTabLitP10N7 +
      (gramNodeWeight 10 8 : ℤ) * pairsWide 380 evenTabLitP10N8 +
      (gramNodeWeight 10 9 : ℤ) * pairsWide 380 evenTabLitP10N9 +
      (gramNodeWeight 10 10 : ℤ) * pairsWide 380 evenTabLitP10N10 +
      (gramNodeWeight 10 11 : ℤ) * pairsWide 380 evenTabLitP10N11 +
      (gramNodeWeight 10 12 : ℤ) * pairsWide 380 evenTabLitP10N12 +
      (gramNodeWeight 10 13 : ℤ) * pairsWide 380 evenTabLitP10N13 +
      (gramNodeWeight 10 14 : ℤ) * pairsWide 380 evenTabLitP10N14 +
      (gramNodeWeight 10 15 : ℤ) * pairsWide 380 evenTabLitP10N15 +
      (gramNodeWeight 10 16 : ℤ) * pairsWide 380 evenTabLitP10N16 +
      (gramNodeWeight 10 17 : ℤ) * pairsWide 380 evenTabLitP10N17 +
      (gramNodeWeight 10 18 : ℤ) * pairsWide 380 evenTabLitP10N18 +
      (gramNodeWeight 10 19 : ℤ) * pairsWide 380 evenTabLitP10N19 +
      (gramNodeWeight 10 20 : ℤ) * pairsWide 380 evenTabLitP10N20 +
      (gramNodeWeight 10 21 : ℤ) * pairsWide 380 evenTabLitP10N21 +
      (gramNodeWeight 10 22 : ℤ) * pairsWide 380 evenTabLitP10N22 +
      (gramNodeWeight 10 23 : ℤ) * pairsWide 380 evenTabLitP10N23 +
      (gramNodeWeight 10 24 : ℤ) * pairsWide 380 evenTabLitP10N24 +
      (gramNodeWeight 10 25 : ℤ) * pairsWide 380 evenTabLitP10N25 +
      (gramNodeWeight 10 26 : ℤ) * pairsWide 380 evenTabLitP10N26 +
      (gramNodeWeight 10 27 : ℤ) * pairsWide 380 evenTabLitP10N27 +
      (gramNodeWeight 10 28 : ℤ) * pairsWide 380 evenTabLitP10N28 +
      (gramNodeWeight 10 29 : ℤ) * pairsWide 380 evenTabLitP10N29 +
      (gramNodeWeight 10 30 : ℤ) * pairsWide 380 evenTabLitP10N30 +
      (gramNodeWeight 10 31 : ℤ) * pairsWide 380 evenTabLitP10N31 +
      zBias 256 380))

/-- The panel `10` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP10 : (evenTabPanelLitP10 : ℤ) = evenTabPanelSum 10 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP10N0).1, (evenTabP10N1).1, (evenTabP10N2).1, (evenTabP10N3).1,
    (evenTabP10N4).1, (evenTabP10N5).1, (evenTabP10N6).1, (evenTabP10N7).1,
    (evenTabP10N8).1, (evenTabP10N9).1, (evenTabP10N10).1, (evenTabP10N11).1,
    (evenTabP10N12).1, (evenTabP10N13).1, (evenTabP10N14).1, (evenTabP10N15).1,
    (evenTabP10N16).1, (evenTabP10N17).1, (evenTabP10N18).1, (evenTabP10N19).1,
    (evenTabP10N20).1, (evenTabP10N21).1, (evenTabP10N22).1, (evenTabP10N23).1,
    (evenTabP10N24).1, (evenTabP10N25).1, (evenTabP10N26).1, (evenTabP10N27).1,
    (evenTabP10N28).1, (evenTabP10N29).1, (evenTabP10N30).1, (evenTabP10N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
