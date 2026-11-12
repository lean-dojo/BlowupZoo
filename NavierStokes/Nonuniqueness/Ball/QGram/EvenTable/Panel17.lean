/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P17G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P17G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P17G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P17G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P17G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P17G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P17G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P17G3

/-!
# The even table kernel on panel `17`

The flags and the coefficient bounds of the `32` nodes of panel `17` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `17`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP17 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 17 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP17N0, evenTabFlagP17N1, evenTabFlagP17N2, evenTabFlagP17N3,
    evenTabFlagP17N4, evenTabFlagP17N5, evenTabFlagP17N6, evenTabFlagP17N7,
    evenTabFlagP17N8, evenTabFlagP17N9, evenTabFlagP17N10, evenTabFlagP17N11,
    evenTabFlagP17N12, evenTabFlagP17N13, evenTabFlagP17N14, evenTabFlagP17N15,
    evenTabFlagP17N16, evenTabFlagP17N17, evenTabFlagP17N18, evenTabFlagP17N19,
    evenTabFlagP17N20, evenTabFlagP17N21, evenTabFlagP17N22, evenTabFlagP17N23,
    evenTabFlagP17N24, evenTabFlagP17N25, evenTabFlagP17N26, evenTabFlagP17N27,
    evenTabFlagP17N28, evenTabFlagP17N29, evenTabFlagP17N30, evenTabFlagP17N31]

/-- At all `32` nodes of panel `17`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP17 : ∀ i < 32, evenTabAbsOk 17 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP17N0).2, (evenTabP17N1).2, (evenTabP17N2).2, (evenTabP17N3).2,
    (evenTabP17N4).2, (evenTabP17N5).2, (evenTabP17N6).2, (evenTabP17N7).2,
    (evenTabP17N8).2, (evenTabP17N9).2, (evenTabP17N10).2, (evenTabP17N11).2,
    (evenTabP17N12).2, (evenTabP17N13).2, (evenTabP17N14).2, (evenTabP17N15).2,
    (evenTabP17N16).2, (evenTabP17N17).2, (evenTabP17N18).2, (evenTabP17N19).2,
    (evenTabP17N20).2, (evenTabP17N21).2, (evenTabP17N22).2, (evenTabP17N23).2,
    (evenTabP17N24).2, (evenTabP17N25).2, (evenTabP17N26).2, (evenTabP17N27).2,
    (evenTabP17N28).2, (evenTabP17N29).2, (evenTabP17N30).2, (evenTabP17N31).2]

/-- The pair rows of the `32` nodes of panel `17` with the node weights, plus the bias. -/
def evenTabPanelLitP17 : ℕ := precomputed% 12160 0x15853434fd6c047e
  computed_nat% (Int.toNat (
      (gramNodeWeight 17 0 : ℤ) * pairsWide 380 evenTabLitP17N0 +
      (gramNodeWeight 17 1 : ℤ) * pairsWide 380 evenTabLitP17N1 +
      (gramNodeWeight 17 2 : ℤ) * pairsWide 380 evenTabLitP17N2 +
      (gramNodeWeight 17 3 : ℤ) * pairsWide 380 evenTabLitP17N3 +
      (gramNodeWeight 17 4 : ℤ) * pairsWide 380 evenTabLitP17N4 +
      (gramNodeWeight 17 5 : ℤ) * pairsWide 380 evenTabLitP17N5 +
      (gramNodeWeight 17 6 : ℤ) * pairsWide 380 evenTabLitP17N6 +
      (gramNodeWeight 17 7 : ℤ) * pairsWide 380 evenTabLitP17N7 +
      (gramNodeWeight 17 8 : ℤ) * pairsWide 380 evenTabLitP17N8 +
      (gramNodeWeight 17 9 : ℤ) * pairsWide 380 evenTabLitP17N9 +
      (gramNodeWeight 17 10 : ℤ) * pairsWide 380 evenTabLitP17N10 +
      (gramNodeWeight 17 11 : ℤ) * pairsWide 380 evenTabLitP17N11 +
      (gramNodeWeight 17 12 : ℤ) * pairsWide 380 evenTabLitP17N12 +
      (gramNodeWeight 17 13 : ℤ) * pairsWide 380 evenTabLitP17N13 +
      (gramNodeWeight 17 14 : ℤ) * pairsWide 380 evenTabLitP17N14 +
      (gramNodeWeight 17 15 : ℤ) * pairsWide 380 evenTabLitP17N15 +
      (gramNodeWeight 17 16 : ℤ) * pairsWide 380 evenTabLitP17N16 +
      (gramNodeWeight 17 17 : ℤ) * pairsWide 380 evenTabLitP17N17 +
      (gramNodeWeight 17 18 : ℤ) * pairsWide 380 evenTabLitP17N18 +
      (gramNodeWeight 17 19 : ℤ) * pairsWide 380 evenTabLitP17N19 +
      (gramNodeWeight 17 20 : ℤ) * pairsWide 380 evenTabLitP17N20 +
      (gramNodeWeight 17 21 : ℤ) * pairsWide 380 evenTabLitP17N21 +
      (gramNodeWeight 17 22 : ℤ) * pairsWide 380 evenTabLitP17N22 +
      (gramNodeWeight 17 23 : ℤ) * pairsWide 380 evenTabLitP17N23 +
      (gramNodeWeight 17 24 : ℤ) * pairsWide 380 evenTabLitP17N24 +
      (gramNodeWeight 17 25 : ℤ) * pairsWide 380 evenTabLitP17N25 +
      (gramNodeWeight 17 26 : ℤ) * pairsWide 380 evenTabLitP17N26 +
      (gramNodeWeight 17 27 : ℤ) * pairsWide 380 evenTabLitP17N27 +
      (gramNodeWeight 17 28 : ℤ) * pairsWide 380 evenTabLitP17N28 +
      (gramNodeWeight 17 29 : ℤ) * pairsWide 380 evenTabLitP17N29 +
      (gramNodeWeight 17 30 : ℤ) * pairsWide 380 evenTabLitP17N30 +
      (gramNodeWeight 17 31 : ℤ) * pairsWide 380 evenTabLitP17N31 +
      zBias 256 380))

/-- The panel `17` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP17 : (evenTabPanelLitP17 : ℤ) = evenTabPanelSum 17 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP17N0).1, (evenTabP17N1).1, (evenTabP17N2).1, (evenTabP17N3).1,
    (evenTabP17N4).1, (evenTabP17N5).1, (evenTabP17N6).1, (evenTabP17N7).1,
    (evenTabP17N8).1, (evenTabP17N9).1, (evenTabP17N10).1, (evenTabP17N11).1,
    (evenTabP17N12).1, (evenTabP17N13).1, (evenTabP17N14).1, (evenTabP17N15).1,
    (evenTabP17N16).1, (evenTabP17N17).1, (evenTabP17N18).1, (evenTabP17N19).1,
    (evenTabP17N20).1, (evenTabP17N21).1, (evenTabP17N22).1, (evenTabP17N23).1,
    (evenTabP17N24).1, (evenTabP17N25).1, (evenTabP17N26).1, (evenTabP17N27).1,
    (evenTabP17N28).1, (evenTabP17N29).1, (evenTabP17N30).1, (evenTabP17N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
