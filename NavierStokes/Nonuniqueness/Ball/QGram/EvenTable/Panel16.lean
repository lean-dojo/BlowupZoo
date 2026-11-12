/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P16G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P16G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P16G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P16G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P16G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P16G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P16G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P16G3

/-!
# The even table kernel on panel `16`

The flags and the coefficient bounds of the `32` nodes of panel `16` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `16`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP16 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 16 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP16N0, evenTabFlagP16N1, evenTabFlagP16N2, evenTabFlagP16N3,
    evenTabFlagP16N4, evenTabFlagP16N5, evenTabFlagP16N6, evenTabFlagP16N7,
    evenTabFlagP16N8, evenTabFlagP16N9, evenTabFlagP16N10, evenTabFlagP16N11,
    evenTabFlagP16N12, evenTabFlagP16N13, evenTabFlagP16N14, evenTabFlagP16N15,
    evenTabFlagP16N16, evenTabFlagP16N17, evenTabFlagP16N18, evenTabFlagP16N19,
    evenTabFlagP16N20, evenTabFlagP16N21, evenTabFlagP16N22, evenTabFlagP16N23,
    evenTabFlagP16N24, evenTabFlagP16N25, evenTabFlagP16N26, evenTabFlagP16N27,
    evenTabFlagP16N28, evenTabFlagP16N29, evenTabFlagP16N30, evenTabFlagP16N31]

/-- At all `32` nodes of panel `16`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP16 : ∀ i < 32, evenTabAbsOk 16 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP16N0).2, (evenTabP16N1).2, (evenTabP16N2).2, (evenTabP16N3).2,
    (evenTabP16N4).2, (evenTabP16N5).2, (evenTabP16N6).2, (evenTabP16N7).2,
    (evenTabP16N8).2, (evenTabP16N9).2, (evenTabP16N10).2, (evenTabP16N11).2,
    (evenTabP16N12).2, (evenTabP16N13).2, (evenTabP16N14).2, (evenTabP16N15).2,
    (evenTabP16N16).2, (evenTabP16N17).2, (evenTabP16N18).2, (evenTabP16N19).2,
    (evenTabP16N20).2, (evenTabP16N21).2, (evenTabP16N22).2, (evenTabP16N23).2,
    (evenTabP16N24).2, (evenTabP16N25).2, (evenTabP16N26).2, (evenTabP16N27).2,
    (evenTabP16N28).2, (evenTabP16N29).2, (evenTabP16N30).2, (evenTabP16N31).2]

/-- The pair rows of the `32` nodes of panel `16` with the node weights, plus the bias. -/
def evenTabPanelLitP16 : ℕ := precomputed% 12160 0x202b5a766e19c2da
  computed_nat% (Int.toNat (
      (gramNodeWeight 16 0 : ℤ) * pairsWide 380 evenTabLitP16N0 +
      (gramNodeWeight 16 1 : ℤ) * pairsWide 380 evenTabLitP16N1 +
      (gramNodeWeight 16 2 : ℤ) * pairsWide 380 evenTabLitP16N2 +
      (gramNodeWeight 16 3 : ℤ) * pairsWide 380 evenTabLitP16N3 +
      (gramNodeWeight 16 4 : ℤ) * pairsWide 380 evenTabLitP16N4 +
      (gramNodeWeight 16 5 : ℤ) * pairsWide 380 evenTabLitP16N5 +
      (gramNodeWeight 16 6 : ℤ) * pairsWide 380 evenTabLitP16N6 +
      (gramNodeWeight 16 7 : ℤ) * pairsWide 380 evenTabLitP16N7 +
      (gramNodeWeight 16 8 : ℤ) * pairsWide 380 evenTabLitP16N8 +
      (gramNodeWeight 16 9 : ℤ) * pairsWide 380 evenTabLitP16N9 +
      (gramNodeWeight 16 10 : ℤ) * pairsWide 380 evenTabLitP16N10 +
      (gramNodeWeight 16 11 : ℤ) * pairsWide 380 evenTabLitP16N11 +
      (gramNodeWeight 16 12 : ℤ) * pairsWide 380 evenTabLitP16N12 +
      (gramNodeWeight 16 13 : ℤ) * pairsWide 380 evenTabLitP16N13 +
      (gramNodeWeight 16 14 : ℤ) * pairsWide 380 evenTabLitP16N14 +
      (gramNodeWeight 16 15 : ℤ) * pairsWide 380 evenTabLitP16N15 +
      (gramNodeWeight 16 16 : ℤ) * pairsWide 380 evenTabLitP16N16 +
      (gramNodeWeight 16 17 : ℤ) * pairsWide 380 evenTabLitP16N17 +
      (gramNodeWeight 16 18 : ℤ) * pairsWide 380 evenTabLitP16N18 +
      (gramNodeWeight 16 19 : ℤ) * pairsWide 380 evenTabLitP16N19 +
      (gramNodeWeight 16 20 : ℤ) * pairsWide 380 evenTabLitP16N20 +
      (gramNodeWeight 16 21 : ℤ) * pairsWide 380 evenTabLitP16N21 +
      (gramNodeWeight 16 22 : ℤ) * pairsWide 380 evenTabLitP16N22 +
      (gramNodeWeight 16 23 : ℤ) * pairsWide 380 evenTabLitP16N23 +
      (gramNodeWeight 16 24 : ℤ) * pairsWide 380 evenTabLitP16N24 +
      (gramNodeWeight 16 25 : ℤ) * pairsWide 380 evenTabLitP16N25 +
      (gramNodeWeight 16 26 : ℤ) * pairsWide 380 evenTabLitP16N26 +
      (gramNodeWeight 16 27 : ℤ) * pairsWide 380 evenTabLitP16N27 +
      (gramNodeWeight 16 28 : ℤ) * pairsWide 380 evenTabLitP16N28 +
      (gramNodeWeight 16 29 : ℤ) * pairsWide 380 evenTabLitP16N29 +
      (gramNodeWeight 16 30 : ℤ) * pairsWide 380 evenTabLitP16N30 +
      (gramNodeWeight 16 31 : ℤ) * pairsWide 380 evenTabLitP16N31 +
      zBias 256 380))

/-- The panel `16` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP16 : (evenTabPanelLitP16 : ℤ) = evenTabPanelSum 16 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP16N0).1, (evenTabP16N1).1, (evenTabP16N2).1, (evenTabP16N3).1,
    (evenTabP16N4).1, (evenTabP16N5).1, (evenTabP16N6).1, (evenTabP16N7).1,
    (evenTabP16N8).1, (evenTabP16N9).1, (evenTabP16N10).1, (evenTabP16N11).1,
    (evenTabP16N12).1, (evenTabP16N13).1, (evenTabP16N14).1, (evenTabP16N15).1,
    (evenTabP16N16).1, (evenTabP16N17).1, (evenTabP16N18).1, (evenTabP16N19).1,
    (evenTabP16N20).1, (evenTabP16N21).1, (evenTabP16N22).1, (evenTabP16N23).1,
    (evenTabP16N24).1, (evenTabP16N25).1, (evenTabP16N26).1, (evenTabP16N27).1,
    (evenTabP16N28).1, (evenTabP16N29).1, (evenTabP16N30).1, (evenTabP16N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
