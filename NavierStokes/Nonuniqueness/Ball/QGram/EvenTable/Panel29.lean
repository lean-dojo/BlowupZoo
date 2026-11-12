/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P29G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P29G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P29G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P29G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P29G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P29G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P29G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P29G3

/-!
# The even table kernel on panel `29`

The flags and the coefficient bounds of the `32` nodes of panel `29` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `29`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP29 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 29 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP29N0, evenTabFlagP29N1, evenTabFlagP29N2, evenTabFlagP29N3,
    evenTabFlagP29N4, evenTabFlagP29N5, evenTabFlagP29N6, evenTabFlagP29N7,
    evenTabFlagP29N8, evenTabFlagP29N9, evenTabFlagP29N10, evenTabFlagP29N11,
    evenTabFlagP29N12, evenTabFlagP29N13, evenTabFlagP29N14, evenTabFlagP29N15,
    evenTabFlagP29N16, evenTabFlagP29N17, evenTabFlagP29N18, evenTabFlagP29N19,
    evenTabFlagP29N20, evenTabFlagP29N21, evenTabFlagP29N22, evenTabFlagP29N23,
    evenTabFlagP29N24, evenTabFlagP29N25, evenTabFlagP29N26, evenTabFlagP29N27,
    evenTabFlagP29N28, evenTabFlagP29N29, evenTabFlagP29N30, evenTabFlagP29N31]

/-- At all `32` nodes of panel `29`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP29 : ∀ i < 32, evenTabAbsOk 29 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP29N0).2, (evenTabP29N1).2, (evenTabP29N2).2, (evenTabP29N3).2,
    (evenTabP29N4).2, (evenTabP29N5).2, (evenTabP29N6).2, (evenTabP29N7).2,
    (evenTabP29N8).2, (evenTabP29N9).2, (evenTabP29N10).2, (evenTabP29N11).2,
    (evenTabP29N12).2, (evenTabP29N13).2, (evenTabP29N14).2, (evenTabP29N15).2,
    (evenTabP29N16).2, (evenTabP29N17).2, (evenTabP29N18).2, (evenTabP29N19).2,
    (evenTabP29N20).2, (evenTabP29N21).2, (evenTabP29N22).2, (evenTabP29N23).2,
    (evenTabP29N24).2, (evenTabP29N25).2, (evenTabP29N26).2, (evenTabP29N27).2,
    (evenTabP29N28).2, (evenTabP29N29).2, (evenTabP29N30).2, (evenTabP29N31).2]

/-- The pair rows of the `32` nodes of panel `29` with the node weights, plus the bias. -/
def evenTabPanelLitP29 : ℕ := precomputed% 12160 0x4f74d76b79180389
  computed_nat% (Int.toNat (
      (gramNodeWeight 29 0 : ℤ) * pairsWide 380 evenTabLitP29N0 +
      (gramNodeWeight 29 1 : ℤ) * pairsWide 380 evenTabLitP29N1 +
      (gramNodeWeight 29 2 : ℤ) * pairsWide 380 evenTabLitP29N2 +
      (gramNodeWeight 29 3 : ℤ) * pairsWide 380 evenTabLitP29N3 +
      (gramNodeWeight 29 4 : ℤ) * pairsWide 380 evenTabLitP29N4 +
      (gramNodeWeight 29 5 : ℤ) * pairsWide 380 evenTabLitP29N5 +
      (gramNodeWeight 29 6 : ℤ) * pairsWide 380 evenTabLitP29N6 +
      (gramNodeWeight 29 7 : ℤ) * pairsWide 380 evenTabLitP29N7 +
      (gramNodeWeight 29 8 : ℤ) * pairsWide 380 evenTabLitP29N8 +
      (gramNodeWeight 29 9 : ℤ) * pairsWide 380 evenTabLitP29N9 +
      (gramNodeWeight 29 10 : ℤ) * pairsWide 380 evenTabLitP29N10 +
      (gramNodeWeight 29 11 : ℤ) * pairsWide 380 evenTabLitP29N11 +
      (gramNodeWeight 29 12 : ℤ) * pairsWide 380 evenTabLitP29N12 +
      (gramNodeWeight 29 13 : ℤ) * pairsWide 380 evenTabLitP29N13 +
      (gramNodeWeight 29 14 : ℤ) * pairsWide 380 evenTabLitP29N14 +
      (gramNodeWeight 29 15 : ℤ) * pairsWide 380 evenTabLitP29N15 +
      (gramNodeWeight 29 16 : ℤ) * pairsWide 380 evenTabLitP29N16 +
      (gramNodeWeight 29 17 : ℤ) * pairsWide 380 evenTabLitP29N17 +
      (gramNodeWeight 29 18 : ℤ) * pairsWide 380 evenTabLitP29N18 +
      (gramNodeWeight 29 19 : ℤ) * pairsWide 380 evenTabLitP29N19 +
      (gramNodeWeight 29 20 : ℤ) * pairsWide 380 evenTabLitP29N20 +
      (gramNodeWeight 29 21 : ℤ) * pairsWide 380 evenTabLitP29N21 +
      (gramNodeWeight 29 22 : ℤ) * pairsWide 380 evenTabLitP29N22 +
      (gramNodeWeight 29 23 : ℤ) * pairsWide 380 evenTabLitP29N23 +
      (gramNodeWeight 29 24 : ℤ) * pairsWide 380 evenTabLitP29N24 +
      (gramNodeWeight 29 25 : ℤ) * pairsWide 380 evenTabLitP29N25 +
      (gramNodeWeight 29 26 : ℤ) * pairsWide 380 evenTabLitP29N26 +
      (gramNodeWeight 29 27 : ℤ) * pairsWide 380 evenTabLitP29N27 +
      (gramNodeWeight 29 28 : ℤ) * pairsWide 380 evenTabLitP29N28 +
      (gramNodeWeight 29 29 : ℤ) * pairsWide 380 evenTabLitP29N29 +
      (gramNodeWeight 29 30 : ℤ) * pairsWide 380 evenTabLitP29N30 +
      (gramNodeWeight 29 31 : ℤ) * pairsWide 380 evenTabLitP29N31 +
      zBias 256 380))

/-- The panel `29` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP29 : (evenTabPanelLitP29 : ℤ) = evenTabPanelSum 29 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP29N0).1, (evenTabP29N1).1, (evenTabP29N2).1, (evenTabP29N3).1,
    (evenTabP29N4).1, (evenTabP29N5).1, (evenTabP29N6).1, (evenTabP29N7).1,
    (evenTabP29N8).1, (evenTabP29N9).1, (evenTabP29N10).1, (evenTabP29N11).1,
    (evenTabP29N12).1, (evenTabP29N13).1, (evenTabP29N14).1, (evenTabP29N15).1,
    (evenTabP29N16).1, (evenTabP29N17).1, (evenTabP29N18).1, (evenTabP29N19).1,
    (evenTabP29N20).1, (evenTabP29N21).1, (evenTabP29N22).1, (evenTabP29N23).1,
    (evenTabP29N24).1, (evenTabP29N25).1, (evenTabP29N26).1, (evenTabP29N27).1,
    (evenTabP29N28).1, (evenTabP29N29).1, (evenTabP29N30).1, (evenTabP29N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
