/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P22G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P22G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P22G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P22G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P22G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P22G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P22G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P22G3

/-!
# The even table kernel on panel `22`

The flags and the coefficient bounds of the `32` nodes of panel `22` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `22`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP22 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 22 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP22N0, evenTabFlagP22N1, evenTabFlagP22N2, evenTabFlagP22N3,
    evenTabFlagP22N4, evenTabFlagP22N5, evenTabFlagP22N6, evenTabFlagP22N7,
    evenTabFlagP22N8, evenTabFlagP22N9, evenTabFlagP22N10, evenTabFlagP22N11,
    evenTabFlagP22N12, evenTabFlagP22N13, evenTabFlagP22N14, evenTabFlagP22N15,
    evenTabFlagP22N16, evenTabFlagP22N17, evenTabFlagP22N18, evenTabFlagP22N19,
    evenTabFlagP22N20, evenTabFlagP22N21, evenTabFlagP22N22, evenTabFlagP22N23,
    evenTabFlagP22N24, evenTabFlagP22N25, evenTabFlagP22N26, evenTabFlagP22N27,
    evenTabFlagP22N28, evenTabFlagP22N29, evenTabFlagP22N30, evenTabFlagP22N31]

/-- At all `32` nodes of panel `22`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP22 : ∀ i < 32, evenTabAbsOk 22 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP22N0).2, (evenTabP22N1).2, (evenTabP22N2).2, (evenTabP22N3).2,
    (evenTabP22N4).2, (evenTabP22N5).2, (evenTabP22N6).2, (evenTabP22N7).2,
    (evenTabP22N8).2, (evenTabP22N9).2, (evenTabP22N10).2, (evenTabP22N11).2,
    (evenTabP22N12).2, (evenTabP22N13).2, (evenTabP22N14).2, (evenTabP22N15).2,
    (evenTabP22N16).2, (evenTabP22N17).2, (evenTabP22N18).2, (evenTabP22N19).2,
    (evenTabP22N20).2, (evenTabP22N21).2, (evenTabP22N22).2, (evenTabP22N23).2,
    (evenTabP22N24).2, (evenTabP22N25).2, (evenTabP22N26).2, (evenTabP22N27).2,
    (evenTabP22N28).2, (evenTabP22N29).2, (evenTabP22N30).2, (evenTabP22N31).2]

/-- The pair rows of the `32` nodes of panel `22` with the node weights, plus the bias. -/
def evenTabPanelLitP22 : ℕ := precomputed% 12160 0xe87bce8c4380c043
  computed_nat% (Int.toNat (
      (gramNodeWeight 22 0 : ℤ) * pairsWide 380 evenTabLitP22N0 +
      (gramNodeWeight 22 1 : ℤ) * pairsWide 380 evenTabLitP22N1 +
      (gramNodeWeight 22 2 : ℤ) * pairsWide 380 evenTabLitP22N2 +
      (gramNodeWeight 22 3 : ℤ) * pairsWide 380 evenTabLitP22N3 +
      (gramNodeWeight 22 4 : ℤ) * pairsWide 380 evenTabLitP22N4 +
      (gramNodeWeight 22 5 : ℤ) * pairsWide 380 evenTabLitP22N5 +
      (gramNodeWeight 22 6 : ℤ) * pairsWide 380 evenTabLitP22N6 +
      (gramNodeWeight 22 7 : ℤ) * pairsWide 380 evenTabLitP22N7 +
      (gramNodeWeight 22 8 : ℤ) * pairsWide 380 evenTabLitP22N8 +
      (gramNodeWeight 22 9 : ℤ) * pairsWide 380 evenTabLitP22N9 +
      (gramNodeWeight 22 10 : ℤ) * pairsWide 380 evenTabLitP22N10 +
      (gramNodeWeight 22 11 : ℤ) * pairsWide 380 evenTabLitP22N11 +
      (gramNodeWeight 22 12 : ℤ) * pairsWide 380 evenTabLitP22N12 +
      (gramNodeWeight 22 13 : ℤ) * pairsWide 380 evenTabLitP22N13 +
      (gramNodeWeight 22 14 : ℤ) * pairsWide 380 evenTabLitP22N14 +
      (gramNodeWeight 22 15 : ℤ) * pairsWide 380 evenTabLitP22N15 +
      (gramNodeWeight 22 16 : ℤ) * pairsWide 380 evenTabLitP22N16 +
      (gramNodeWeight 22 17 : ℤ) * pairsWide 380 evenTabLitP22N17 +
      (gramNodeWeight 22 18 : ℤ) * pairsWide 380 evenTabLitP22N18 +
      (gramNodeWeight 22 19 : ℤ) * pairsWide 380 evenTabLitP22N19 +
      (gramNodeWeight 22 20 : ℤ) * pairsWide 380 evenTabLitP22N20 +
      (gramNodeWeight 22 21 : ℤ) * pairsWide 380 evenTabLitP22N21 +
      (gramNodeWeight 22 22 : ℤ) * pairsWide 380 evenTabLitP22N22 +
      (gramNodeWeight 22 23 : ℤ) * pairsWide 380 evenTabLitP22N23 +
      (gramNodeWeight 22 24 : ℤ) * pairsWide 380 evenTabLitP22N24 +
      (gramNodeWeight 22 25 : ℤ) * pairsWide 380 evenTabLitP22N25 +
      (gramNodeWeight 22 26 : ℤ) * pairsWide 380 evenTabLitP22N26 +
      (gramNodeWeight 22 27 : ℤ) * pairsWide 380 evenTabLitP22N27 +
      (gramNodeWeight 22 28 : ℤ) * pairsWide 380 evenTabLitP22N28 +
      (gramNodeWeight 22 29 : ℤ) * pairsWide 380 evenTabLitP22N29 +
      (gramNodeWeight 22 30 : ℤ) * pairsWide 380 evenTabLitP22N30 +
      (gramNodeWeight 22 31 : ℤ) * pairsWide 380 evenTabLitP22N31 +
      zBias 256 380))

/-- The panel `22` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP22 : (evenTabPanelLitP22 : ℤ) = evenTabPanelSum 22 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP22N0).1, (evenTabP22N1).1, (evenTabP22N2).1, (evenTabP22N3).1,
    (evenTabP22N4).1, (evenTabP22N5).1, (evenTabP22N6).1, (evenTabP22N7).1,
    (evenTabP22N8).1, (evenTabP22N9).1, (evenTabP22N10).1, (evenTabP22N11).1,
    (evenTabP22N12).1, (evenTabP22N13).1, (evenTabP22N14).1, (evenTabP22N15).1,
    (evenTabP22N16).1, (evenTabP22N17).1, (evenTabP22N18).1, (evenTabP22N19).1,
    (evenTabP22N20).1, (evenTabP22N21).1, (evenTabP22N22).1, (evenTabP22N23).1,
    (evenTabP22N24).1, (evenTabP22N25).1, (evenTabP22N26).1, (evenTabP22N27).1,
    (evenTabP22N28).1, (evenTabP22N29).1, (evenTabP22N30).1, (evenTabP22N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
