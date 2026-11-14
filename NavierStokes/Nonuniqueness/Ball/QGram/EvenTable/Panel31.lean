/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P31G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P31G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P31G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P31G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P31G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P31G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P31G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P31G3

/-!
# The even table kernel on panel `31`

The flags and the coefficient bounds of the `32` nodes of panel `31` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `31`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP31 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 31 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP31N0, evenTabFlagP31N1, evenTabFlagP31N2, evenTabFlagP31N3,
    evenTabFlagP31N4, evenTabFlagP31N5, evenTabFlagP31N6, evenTabFlagP31N7,
    evenTabFlagP31N8, evenTabFlagP31N9, evenTabFlagP31N10, evenTabFlagP31N11,
    evenTabFlagP31N12, evenTabFlagP31N13, evenTabFlagP31N14, evenTabFlagP31N15,
    evenTabFlagP31N16, evenTabFlagP31N17, evenTabFlagP31N18, evenTabFlagP31N19,
    evenTabFlagP31N20, evenTabFlagP31N21, evenTabFlagP31N22, evenTabFlagP31N23,
    evenTabFlagP31N24, evenTabFlagP31N25, evenTabFlagP31N26, evenTabFlagP31N27,
    evenTabFlagP31N28, evenTabFlagP31N29, evenTabFlagP31N30, evenTabFlagP31N31]

/-- At all `32` nodes of panel `31`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP31 : ∀ i < 32, evenTabAbsOk 31 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP31N0).2, (evenTabP31N1).2, (evenTabP31N2).2, (evenTabP31N3).2,
    (evenTabP31N4).2, (evenTabP31N5).2, (evenTabP31N6).2, (evenTabP31N7).2,
    (evenTabP31N8).2, (evenTabP31N9).2, (evenTabP31N10).2, (evenTabP31N11).2,
    (evenTabP31N12).2, (evenTabP31N13).2, (evenTabP31N14).2, (evenTabP31N15).2,
    (evenTabP31N16).2, (evenTabP31N17).2, (evenTabP31N18).2, (evenTabP31N19).2,
    (evenTabP31N20).2, (evenTabP31N21).2, (evenTabP31N22).2, (evenTabP31N23).2,
    (evenTabP31N24).2, (evenTabP31N25).2, (evenTabP31N26).2, (evenTabP31N27).2,
    (evenTabP31N28).2, (evenTabP31N29).2, (evenTabP31N30).2, (evenTabP31N31).2]

/-- The pair rows of the `32` nodes of panel `31` with the node weights, plus the bias. -/
def evenTabPanelLitP31 : ℕ := precomputed% 12160 0xda6c10f755eb75cf
  computed_nat% (Int.toNat (
      (gramNodeWeight 31 0 : ℤ) * pairsWide 380 evenTabLitP31N0 +
      (gramNodeWeight 31 1 : ℤ) * pairsWide 380 evenTabLitP31N1 +
      (gramNodeWeight 31 2 : ℤ) * pairsWide 380 evenTabLitP31N2 +
      (gramNodeWeight 31 3 : ℤ) * pairsWide 380 evenTabLitP31N3 +
      (gramNodeWeight 31 4 : ℤ) * pairsWide 380 evenTabLitP31N4 +
      (gramNodeWeight 31 5 : ℤ) * pairsWide 380 evenTabLitP31N5 +
      (gramNodeWeight 31 6 : ℤ) * pairsWide 380 evenTabLitP31N6 +
      (gramNodeWeight 31 7 : ℤ) * pairsWide 380 evenTabLitP31N7 +
      (gramNodeWeight 31 8 : ℤ) * pairsWide 380 evenTabLitP31N8 +
      (gramNodeWeight 31 9 : ℤ) * pairsWide 380 evenTabLitP31N9 +
      (gramNodeWeight 31 10 : ℤ) * pairsWide 380 evenTabLitP31N10 +
      (gramNodeWeight 31 11 : ℤ) * pairsWide 380 evenTabLitP31N11 +
      (gramNodeWeight 31 12 : ℤ) * pairsWide 380 evenTabLitP31N12 +
      (gramNodeWeight 31 13 : ℤ) * pairsWide 380 evenTabLitP31N13 +
      (gramNodeWeight 31 14 : ℤ) * pairsWide 380 evenTabLitP31N14 +
      (gramNodeWeight 31 15 : ℤ) * pairsWide 380 evenTabLitP31N15 +
      (gramNodeWeight 31 16 : ℤ) * pairsWide 380 evenTabLitP31N16 +
      (gramNodeWeight 31 17 : ℤ) * pairsWide 380 evenTabLitP31N17 +
      (gramNodeWeight 31 18 : ℤ) * pairsWide 380 evenTabLitP31N18 +
      (gramNodeWeight 31 19 : ℤ) * pairsWide 380 evenTabLitP31N19 +
      (gramNodeWeight 31 20 : ℤ) * pairsWide 380 evenTabLitP31N20 +
      (gramNodeWeight 31 21 : ℤ) * pairsWide 380 evenTabLitP31N21 +
      (gramNodeWeight 31 22 : ℤ) * pairsWide 380 evenTabLitP31N22 +
      (gramNodeWeight 31 23 : ℤ) * pairsWide 380 evenTabLitP31N23 +
      (gramNodeWeight 31 24 : ℤ) * pairsWide 380 evenTabLitP31N24 +
      (gramNodeWeight 31 25 : ℤ) * pairsWide 380 evenTabLitP31N25 +
      (gramNodeWeight 31 26 : ℤ) * pairsWide 380 evenTabLitP31N26 +
      (gramNodeWeight 31 27 : ℤ) * pairsWide 380 evenTabLitP31N27 +
      (gramNodeWeight 31 28 : ℤ) * pairsWide 380 evenTabLitP31N28 +
      (gramNodeWeight 31 29 : ℤ) * pairsWide 380 evenTabLitP31N29 +
      (gramNodeWeight 31 30 : ℤ) * pairsWide 380 evenTabLitP31N30 +
      (gramNodeWeight 31 31 : ℤ) * pairsWide 380 evenTabLitP31N31 +
      zBias 256 380))

/-- The panel `31` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP31 : (evenTabPanelLitP31 : ℤ) = evenTabPanelSum 31 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP31N0).1, (evenTabP31N1).1, (evenTabP31N2).1, (evenTabP31N3).1,
    (evenTabP31N4).1, (evenTabP31N5).1, (evenTabP31N6).1, (evenTabP31N7).1,
    (evenTabP31N8).1, (evenTabP31N9).1, (evenTabP31N10).1, (evenTabP31N11).1,
    (evenTabP31N12).1, (evenTabP31N13).1, (evenTabP31N14).1, (evenTabP31N15).1,
    (evenTabP31N16).1, (evenTabP31N17).1, (evenTabP31N18).1, (evenTabP31N19).1,
    (evenTabP31N20).1, (evenTabP31N21).1, (evenTabP31N22).1, (evenTabP31N23).1,
    (evenTabP31N24).1, (evenTabP31N25).1, (evenTabP31N26).1, (evenTabP31N27).1,
    (evenTabP31N28).1, (evenTabP31N29).1, (evenTabP31N30).1, (evenTabP31N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
