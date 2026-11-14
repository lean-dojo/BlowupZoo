/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P20G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P20G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P20G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P20G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P20G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P20G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P20G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P20G3

/-!
# The even table kernel on panel `20`

The flags and the coefficient bounds of the `32` nodes of panel `20` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `20`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP20 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 20 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP20N0, evenTabFlagP20N1, evenTabFlagP20N2, evenTabFlagP20N3,
    evenTabFlagP20N4, evenTabFlagP20N5, evenTabFlagP20N6, evenTabFlagP20N7,
    evenTabFlagP20N8, evenTabFlagP20N9, evenTabFlagP20N10, evenTabFlagP20N11,
    evenTabFlagP20N12, evenTabFlagP20N13, evenTabFlagP20N14, evenTabFlagP20N15,
    evenTabFlagP20N16, evenTabFlagP20N17, evenTabFlagP20N18, evenTabFlagP20N19,
    evenTabFlagP20N20, evenTabFlagP20N21, evenTabFlagP20N22, evenTabFlagP20N23,
    evenTabFlagP20N24, evenTabFlagP20N25, evenTabFlagP20N26, evenTabFlagP20N27,
    evenTabFlagP20N28, evenTabFlagP20N29, evenTabFlagP20N30, evenTabFlagP20N31]

/-- At all `32` nodes of panel `20`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP20 : ∀ i < 32, evenTabAbsOk 20 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP20N0).2, (evenTabP20N1).2, (evenTabP20N2).2, (evenTabP20N3).2,
    (evenTabP20N4).2, (evenTabP20N5).2, (evenTabP20N6).2, (evenTabP20N7).2,
    (evenTabP20N8).2, (evenTabP20N9).2, (evenTabP20N10).2, (evenTabP20N11).2,
    (evenTabP20N12).2, (evenTabP20N13).2, (evenTabP20N14).2, (evenTabP20N15).2,
    (evenTabP20N16).2, (evenTabP20N17).2, (evenTabP20N18).2, (evenTabP20N19).2,
    (evenTabP20N20).2, (evenTabP20N21).2, (evenTabP20N22).2, (evenTabP20N23).2,
    (evenTabP20N24).2, (evenTabP20N25).2, (evenTabP20N26).2, (evenTabP20N27).2,
    (evenTabP20N28).2, (evenTabP20N29).2, (evenTabP20N30).2, (evenTabP20N31).2]

/-- The pair rows of the `32` nodes of panel `20` with the node weights, plus the bias. -/
def evenTabPanelLitP20 : ℕ := precomputed% 12160 0x2ee0678d541db6cb
  computed_nat% (Int.toNat (
      (gramNodeWeight 20 0 : ℤ) * pairsWide 380 evenTabLitP20N0 +
      (gramNodeWeight 20 1 : ℤ) * pairsWide 380 evenTabLitP20N1 +
      (gramNodeWeight 20 2 : ℤ) * pairsWide 380 evenTabLitP20N2 +
      (gramNodeWeight 20 3 : ℤ) * pairsWide 380 evenTabLitP20N3 +
      (gramNodeWeight 20 4 : ℤ) * pairsWide 380 evenTabLitP20N4 +
      (gramNodeWeight 20 5 : ℤ) * pairsWide 380 evenTabLitP20N5 +
      (gramNodeWeight 20 6 : ℤ) * pairsWide 380 evenTabLitP20N6 +
      (gramNodeWeight 20 7 : ℤ) * pairsWide 380 evenTabLitP20N7 +
      (gramNodeWeight 20 8 : ℤ) * pairsWide 380 evenTabLitP20N8 +
      (gramNodeWeight 20 9 : ℤ) * pairsWide 380 evenTabLitP20N9 +
      (gramNodeWeight 20 10 : ℤ) * pairsWide 380 evenTabLitP20N10 +
      (gramNodeWeight 20 11 : ℤ) * pairsWide 380 evenTabLitP20N11 +
      (gramNodeWeight 20 12 : ℤ) * pairsWide 380 evenTabLitP20N12 +
      (gramNodeWeight 20 13 : ℤ) * pairsWide 380 evenTabLitP20N13 +
      (gramNodeWeight 20 14 : ℤ) * pairsWide 380 evenTabLitP20N14 +
      (gramNodeWeight 20 15 : ℤ) * pairsWide 380 evenTabLitP20N15 +
      (gramNodeWeight 20 16 : ℤ) * pairsWide 380 evenTabLitP20N16 +
      (gramNodeWeight 20 17 : ℤ) * pairsWide 380 evenTabLitP20N17 +
      (gramNodeWeight 20 18 : ℤ) * pairsWide 380 evenTabLitP20N18 +
      (gramNodeWeight 20 19 : ℤ) * pairsWide 380 evenTabLitP20N19 +
      (gramNodeWeight 20 20 : ℤ) * pairsWide 380 evenTabLitP20N20 +
      (gramNodeWeight 20 21 : ℤ) * pairsWide 380 evenTabLitP20N21 +
      (gramNodeWeight 20 22 : ℤ) * pairsWide 380 evenTabLitP20N22 +
      (gramNodeWeight 20 23 : ℤ) * pairsWide 380 evenTabLitP20N23 +
      (gramNodeWeight 20 24 : ℤ) * pairsWide 380 evenTabLitP20N24 +
      (gramNodeWeight 20 25 : ℤ) * pairsWide 380 evenTabLitP20N25 +
      (gramNodeWeight 20 26 : ℤ) * pairsWide 380 evenTabLitP20N26 +
      (gramNodeWeight 20 27 : ℤ) * pairsWide 380 evenTabLitP20N27 +
      (gramNodeWeight 20 28 : ℤ) * pairsWide 380 evenTabLitP20N28 +
      (gramNodeWeight 20 29 : ℤ) * pairsWide 380 evenTabLitP20N29 +
      (gramNodeWeight 20 30 : ℤ) * pairsWide 380 evenTabLitP20N30 +
      (gramNodeWeight 20 31 : ℤ) * pairsWide 380 evenTabLitP20N31 +
      zBias 256 380))

/-- The panel `20` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP20 : (evenTabPanelLitP20 : ℤ) = evenTabPanelSum 20 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP20N0).1, (evenTabP20N1).1, (evenTabP20N2).1, (evenTabP20N3).1,
    (evenTabP20N4).1, (evenTabP20N5).1, (evenTabP20N6).1, (evenTabP20N7).1,
    (evenTabP20N8).1, (evenTabP20N9).1, (evenTabP20N10).1, (evenTabP20N11).1,
    (evenTabP20N12).1, (evenTabP20N13).1, (evenTabP20N14).1, (evenTabP20N15).1,
    (evenTabP20N16).1, (evenTabP20N17).1, (evenTabP20N18).1, (evenTabP20N19).1,
    (evenTabP20N20).1, (evenTabP20N21).1, (evenTabP20N22).1, (evenTabP20N23).1,
    (evenTabP20N24).1, (evenTabP20N25).1, (evenTabP20N26).1, (evenTabP20N27).1,
    (evenTabP20N28).1, (evenTabP20N29).1, (evenTabP20N30).1, (evenTabP20N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
