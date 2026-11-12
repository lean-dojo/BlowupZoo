/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P24G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P24G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P24G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P24G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P24G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P24G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P24G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P24G3

/-!
# The even table kernel on panel `24`

The flags and the coefficient bounds of the `32` nodes of panel `24` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `24`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP24 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 24 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP24N0, evenTabFlagP24N1, evenTabFlagP24N2, evenTabFlagP24N3,
    evenTabFlagP24N4, evenTabFlagP24N5, evenTabFlagP24N6, evenTabFlagP24N7,
    evenTabFlagP24N8, evenTabFlagP24N9, evenTabFlagP24N10, evenTabFlagP24N11,
    evenTabFlagP24N12, evenTabFlagP24N13, evenTabFlagP24N14, evenTabFlagP24N15,
    evenTabFlagP24N16, evenTabFlagP24N17, evenTabFlagP24N18, evenTabFlagP24N19,
    evenTabFlagP24N20, evenTabFlagP24N21, evenTabFlagP24N22, evenTabFlagP24N23,
    evenTabFlagP24N24, evenTabFlagP24N25, evenTabFlagP24N26, evenTabFlagP24N27,
    evenTabFlagP24N28, evenTabFlagP24N29, evenTabFlagP24N30, evenTabFlagP24N31]

/-- At all `32` nodes of panel `24`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP24 : ∀ i < 32, evenTabAbsOk 24 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP24N0).2, (evenTabP24N1).2, (evenTabP24N2).2, (evenTabP24N3).2,
    (evenTabP24N4).2, (evenTabP24N5).2, (evenTabP24N6).2, (evenTabP24N7).2,
    (evenTabP24N8).2, (evenTabP24N9).2, (evenTabP24N10).2, (evenTabP24N11).2,
    (evenTabP24N12).2, (evenTabP24N13).2, (evenTabP24N14).2, (evenTabP24N15).2,
    (evenTabP24N16).2, (evenTabP24N17).2, (evenTabP24N18).2, (evenTabP24N19).2,
    (evenTabP24N20).2, (evenTabP24N21).2, (evenTabP24N22).2, (evenTabP24N23).2,
    (evenTabP24N24).2, (evenTabP24N25).2, (evenTabP24N26).2, (evenTabP24N27).2,
    (evenTabP24N28).2, (evenTabP24N29).2, (evenTabP24N30).2, (evenTabP24N31).2]

/-- The pair rows of the `32` nodes of panel `24` with the node weights, plus the bias. -/
def evenTabPanelLitP24 : ℕ := precomputed% 12160 0x013056f08867551a
  computed_nat% (Int.toNat (
      (gramNodeWeight 24 0 : ℤ) * pairsWide 380 evenTabLitP24N0 +
      (gramNodeWeight 24 1 : ℤ) * pairsWide 380 evenTabLitP24N1 +
      (gramNodeWeight 24 2 : ℤ) * pairsWide 380 evenTabLitP24N2 +
      (gramNodeWeight 24 3 : ℤ) * pairsWide 380 evenTabLitP24N3 +
      (gramNodeWeight 24 4 : ℤ) * pairsWide 380 evenTabLitP24N4 +
      (gramNodeWeight 24 5 : ℤ) * pairsWide 380 evenTabLitP24N5 +
      (gramNodeWeight 24 6 : ℤ) * pairsWide 380 evenTabLitP24N6 +
      (gramNodeWeight 24 7 : ℤ) * pairsWide 380 evenTabLitP24N7 +
      (gramNodeWeight 24 8 : ℤ) * pairsWide 380 evenTabLitP24N8 +
      (gramNodeWeight 24 9 : ℤ) * pairsWide 380 evenTabLitP24N9 +
      (gramNodeWeight 24 10 : ℤ) * pairsWide 380 evenTabLitP24N10 +
      (gramNodeWeight 24 11 : ℤ) * pairsWide 380 evenTabLitP24N11 +
      (gramNodeWeight 24 12 : ℤ) * pairsWide 380 evenTabLitP24N12 +
      (gramNodeWeight 24 13 : ℤ) * pairsWide 380 evenTabLitP24N13 +
      (gramNodeWeight 24 14 : ℤ) * pairsWide 380 evenTabLitP24N14 +
      (gramNodeWeight 24 15 : ℤ) * pairsWide 380 evenTabLitP24N15 +
      (gramNodeWeight 24 16 : ℤ) * pairsWide 380 evenTabLitP24N16 +
      (gramNodeWeight 24 17 : ℤ) * pairsWide 380 evenTabLitP24N17 +
      (gramNodeWeight 24 18 : ℤ) * pairsWide 380 evenTabLitP24N18 +
      (gramNodeWeight 24 19 : ℤ) * pairsWide 380 evenTabLitP24N19 +
      (gramNodeWeight 24 20 : ℤ) * pairsWide 380 evenTabLitP24N20 +
      (gramNodeWeight 24 21 : ℤ) * pairsWide 380 evenTabLitP24N21 +
      (gramNodeWeight 24 22 : ℤ) * pairsWide 380 evenTabLitP24N22 +
      (gramNodeWeight 24 23 : ℤ) * pairsWide 380 evenTabLitP24N23 +
      (gramNodeWeight 24 24 : ℤ) * pairsWide 380 evenTabLitP24N24 +
      (gramNodeWeight 24 25 : ℤ) * pairsWide 380 evenTabLitP24N25 +
      (gramNodeWeight 24 26 : ℤ) * pairsWide 380 evenTabLitP24N26 +
      (gramNodeWeight 24 27 : ℤ) * pairsWide 380 evenTabLitP24N27 +
      (gramNodeWeight 24 28 : ℤ) * pairsWide 380 evenTabLitP24N28 +
      (gramNodeWeight 24 29 : ℤ) * pairsWide 380 evenTabLitP24N29 +
      (gramNodeWeight 24 30 : ℤ) * pairsWide 380 evenTabLitP24N30 +
      (gramNodeWeight 24 31 : ℤ) * pairsWide 380 evenTabLitP24N31 +
      zBias 256 380))

/-- The panel `24` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP24 : (evenTabPanelLitP24 : ℤ) = evenTabPanelSum 24 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP24N0).1, (evenTabP24N1).1, (evenTabP24N2).1, (evenTabP24N3).1,
    (evenTabP24N4).1, (evenTabP24N5).1, (evenTabP24N6).1, (evenTabP24N7).1,
    (evenTabP24N8).1, (evenTabP24N9).1, (evenTabP24N10).1, (evenTabP24N11).1,
    (evenTabP24N12).1, (evenTabP24N13).1, (evenTabP24N14).1, (evenTabP24N15).1,
    (evenTabP24N16).1, (evenTabP24N17).1, (evenTabP24N18).1, (evenTabP24N19).1,
    (evenTabP24N20).1, (evenTabP24N21).1, (evenTabP24N22).1, (evenTabP24N23).1,
    (evenTabP24N24).1, (evenTabP24N25).1, (evenTabP24N26).1, (evenTabP24N27).1,
    (evenTabP24N28).1, (evenTabP24N29).1, (evenTabP24N30).1, (evenTabP24N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
