/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P2G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P2G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P2G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P2G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P2G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P2G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P2G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P2G3

/-!
# The even table kernel on panel `2`

The flags and the coefficient bounds of the `32` nodes of panel `2` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `2`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP2 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 2 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP2N0, evenTabFlagP2N1, evenTabFlagP2N2, evenTabFlagP2N3,
    evenTabFlagP2N4, evenTabFlagP2N5, evenTabFlagP2N6, evenTabFlagP2N7,
    evenTabFlagP2N8, evenTabFlagP2N9, evenTabFlagP2N10, evenTabFlagP2N11,
    evenTabFlagP2N12, evenTabFlagP2N13, evenTabFlagP2N14, evenTabFlagP2N15,
    evenTabFlagP2N16, evenTabFlagP2N17, evenTabFlagP2N18, evenTabFlagP2N19,
    evenTabFlagP2N20, evenTabFlagP2N21, evenTabFlagP2N22, evenTabFlagP2N23,
    evenTabFlagP2N24, evenTabFlagP2N25, evenTabFlagP2N26, evenTabFlagP2N27,
    evenTabFlagP2N28, evenTabFlagP2N29, evenTabFlagP2N30, evenTabFlagP2N31]

/-- At all `32` nodes of panel `2`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP2 : ∀ i < 32, evenTabAbsOk 2 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP2N0).2, (evenTabP2N1).2, (evenTabP2N2).2, (evenTabP2N3).2,
    (evenTabP2N4).2, (evenTabP2N5).2, (evenTabP2N6).2, (evenTabP2N7).2,
    (evenTabP2N8).2, (evenTabP2N9).2, (evenTabP2N10).2, (evenTabP2N11).2,
    (evenTabP2N12).2, (evenTabP2N13).2, (evenTabP2N14).2, (evenTabP2N15).2,
    (evenTabP2N16).2, (evenTabP2N17).2, (evenTabP2N18).2, (evenTabP2N19).2,
    (evenTabP2N20).2, (evenTabP2N21).2, (evenTabP2N22).2, (evenTabP2N23).2,
    (evenTabP2N24).2, (evenTabP2N25).2, (evenTabP2N26).2, (evenTabP2N27).2,
    (evenTabP2N28).2, (evenTabP2N29).2, (evenTabP2N30).2, (evenTabP2N31).2]

/-- The pair rows of the `32` nodes of panel `2` with the node weights, plus the bias. -/
def evenTabPanelLitP2 : ℕ := precomputed% 12160 0xc55b923051f24db2
  computed_nat% (Int.toNat (
      (gramNodeWeight 2 0 : ℤ) * pairsWide 380 evenTabLitP2N0 +
      (gramNodeWeight 2 1 : ℤ) * pairsWide 380 evenTabLitP2N1 +
      (gramNodeWeight 2 2 : ℤ) * pairsWide 380 evenTabLitP2N2 +
      (gramNodeWeight 2 3 : ℤ) * pairsWide 380 evenTabLitP2N3 +
      (gramNodeWeight 2 4 : ℤ) * pairsWide 380 evenTabLitP2N4 +
      (gramNodeWeight 2 5 : ℤ) * pairsWide 380 evenTabLitP2N5 +
      (gramNodeWeight 2 6 : ℤ) * pairsWide 380 evenTabLitP2N6 +
      (gramNodeWeight 2 7 : ℤ) * pairsWide 380 evenTabLitP2N7 +
      (gramNodeWeight 2 8 : ℤ) * pairsWide 380 evenTabLitP2N8 +
      (gramNodeWeight 2 9 : ℤ) * pairsWide 380 evenTabLitP2N9 +
      (gramNodeWeight 2 10 : ℤ) * pairsWide 380 evenTabLitP2N10 +
      (gramNodeWeight 2 11 : ℤ) * pairsWide 380 evenTabLitP2N11 +
      (gramNodeWeight 2 12 : ℤ) * pairsWide 380 evenTabLitP2N12 +
      (gramNodeWeight 2 13 : ℤ) * pairsWide 380 evenTabLitP2N13 +
      (gramNodeWeight 2 14 : ℤ) * pairsWide 380 evenTabLitP2N14 +
      (gramNodeWeight 2 15 : ℤ) * pairsWide 380 evenTabLitP2N15 +
      (gramNodeWeight 2 16 : ℤ) * pairsWide 380 evenTabLitP2N16 +
      (gramNodeWeight 2 17 : ℤ) * pairsWide 380 evenTabLitP2N17 +
      (gramNodeWeight 2 18 : ℤ) * pairsWide 380 evenTabLitP2N18 +
      (gramNodeWeight 2 19 : ℤ) * pairsWide 380 evenTabLitP2N19 +
      (gramNodeWeight 2 20 : ℤ) * pairsWide 380 evenTabLitP2N20 +
      (gramNodeWeight 2 21 : ℤ) * pairsWide 380 evenTabLitP2N21 +
      (gramNodeWeight 2 22 : ℤ) * pairsWide 380 evenTabLitP2N22 +
      (gramNodeWeight 2 23 : ℤ) * pairsWide 380 evenTabLitP2N23 +
      (gramNodeWeight 2 24 : ℤ) * pairsWide 380 evenTabLitP2N24 +
      (gramNodeWeight 2 25 : ℤ) * pairsWide 380 evenTabLitP2N25 +
      (gramNodeWeight 2 26 : ℤ) * pairsWide 380 evenTabLitP2N26 +
      (gramNodeWeight 2 27 : ℤ) * pairsWide 380 evenTabLitP2N27 +
      (gramNodeWeight 2 28 : ℤ) * pairsWide 380 evenTabLitP2N28 +
      (gramNodeWeight 2 29 : ℤ) * pairsWide 380 evenTabLitP2N29 +
      (gramNodeWeight 2 30 : ℤ) * pairsWide 380 evenTabLitP2N30 +
      (gramNodeWeight 2 31 : ℤ) * pairsWide 380 evenTabLitP2N31 +
      zBias 256 380))

/-- The panel `2` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP2 : (evenTabPanelLitP2 : ℤ) = evenTabPanelSum 2 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP2N0).1, (evenTabP2N1).1, (evenTabP2N2).1, (evenTabP2N3).1,
    (evenTabP2N4).1, (evenTabP2N5).1, (evenTabP2N6).1, (evenTabP2N7).1,
    (evenTabP2N8).1, (evenTabP2N9).1, (evenTabP2N10).1, (evenTabP2N11).1,
    (evenTabP2N12).1, (evenTabP2N13).1, (evenTabP2N14).1, (evenTabP2N15).1,
    (evenTabP2N16).1, (evenTabP2N17).1, (evenTabP2N18).1, (evenTabP2N19).1,
    (evenTabP2N20).1, (evenTabP2N21).1, (evenTabP2N22).1, (evenTabP2N23).1,
    (evenTabP2N24).1, (evenTabP2N25).1, (evenTabP2N26).1, (evenTabP2N27).1,
    (evenTabP2N28).1, (evenTabP2N29).1, (evenTabP2N30).1, (evenTabP2N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
