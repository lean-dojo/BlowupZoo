/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P11G0
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P11G1
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P11G2
public import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P11G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P11G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P11G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P11G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.EvenTable.P11G3

/-!
# The even table kernel on panel `11`

The flags and the coefficient bounds of the `32` nodes of panel `11` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At all `32` nodes of panel `11`, the output of `evenTabOut` has `1` in its
`128`-bit flag slot `380`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem evenTabFlagsP11 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenTabOut 11 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [evenTabFlagP11N0, evenTabFlagP11N1, evenTabFlagP11N2, evenTabFlagP11N3,
    evenTabFlagP11N4, evenTabFlagP11N5, evenTabFlagP11N6, evenTabFlagP11N7,
    evenTabFlagP11N8, evenTabFlagP11N9, evenTabFlagP11N10, evenTabFlagP11N11,
    evenTabFlagP11N12, evenTabFlagP11N13, evenTabFlagP11N14, evenTabFlagP11N15,
    evenTabFlagP11N16, evenTabFlagP11N17, evenTabFlagP11N18, evenTabFlagP11N19,
    evenTabFlagP11N20, evenTabFlagP11N21, evenTabFlagP11N22, evenTabFlagP11N23,
    evenTabFlagP11N24, evenTabFlagP11N25, evenTabFlagP11N26, evenTabFlagP11N27,
    evenTabFlagP11N28, evenTabFlagP11N29, evenTabFlagP11N30, evenTabFlagP11N31]

/-- At all `32` nodes of panel `11`, each component of every one of the `19` intermediate
tables has coefficient sum at most `2^51`, as checked by `evenTabAbsOk`. -/
theorem evenTabAbsP11 : ∀ i < 32, evenTabAbsOk 11 i = true := by
  intro i hi
  interval_cases i
  exacts [(evenTabP11N0).2, (evenTabP11N1).2, (evenTabP11N2).2, (evenTabP11N3).2,
    (evenTabP11N4).2, (evenTabP11N5).2, (evenTabP11N6).2, (evenTabP11N7).2,
    (evenTabP11N8).2, (evenTabP11N9).2, (evenTabP11N10).2, (evenTabP11N11).2,
    (evenTabP11N12).2, (evenTabP11N13).2, (evenTabP11N14).2, (evenTabP11N15).2,
    (evenTabP11N16).2, (evenTabP11N17).2, (evenTabP11N18).2, (evenTabP11N19).2,
    (evenTabP11N20).2, (evenTabP11N21).2, (evenTabP11N22).2, (evenTabP11N23).2,
    (evenTabP11N24).2, (evenTabP11N25).2, (evenTabP11N26).2, (evenTabP11N27).2,
    (evenTabP11N28).2, (evenTabP11N29).2, (evenTabP11N30).2, (evenTabP11N31).2]

/-- The pair rows of the `32` nodes of panel `11` with the node weights, plus the bias. -/
def evenTabPanelLitP11 : ℕ := precomputed% 12160 0x001743b19a2299c2
  computed_nat% (Int.toNat (
      (gramNodeWeight 11 0 : ℤ) * pairsWide 380 evenTabLitP11N0 +
      (gramNodeWeight 11 1 : ℤ) * pairsWide 380 evenTabLitP11N1 +
      (gramNodeWeight 11 2 : ℤ) * pairsWide 380 evenTabLitP11N2 +
      (gramNodeWeight 11 3 : ℤ) * pairsWide 380 evenTabLitP11N3 +
      (gramNodeWeight 11 4 : ℤ) * pairsWide 380 evenTabLitP11N4 +
      (gramNodeWeight 11 5 : ℤ) * pairsWide 380 evenTabLitP11N5 +
      (gramNodeWeight 11 6 : ℤ) * pairsWide 380 evenTabLitP11N6 +
      (gramNodeWeight 11 7 : ℤ) * pairsWide 380 evenTabLitP11N7 +
      (gramNodeWeight 11 8 : ℤ) * pairsWide 380 evenTabLitP11N8 +
      (gramNodeWeight 11 9 : ℤ) * pairsWide 380 evenTabLitP11N9 +
      (gramNodeWeight 11 10 : ℤ) * pairsWide 380 evenTabLitP11N10 +
      (gramNodeWeight 11 11 : ℤ) * pairsWide 380 evenTabLitP11N11 +
      (gramNodeWeight 11 12 : ℤ) * pairsWide 380 evenTabLitP11N12 +
      (gramNodeWeight 11 13 : ℤ) * pairsWide 380 evenTabLitP11N13 +
      (gramNodeWeight 11 14 : ℤ) * pairsWide 380 evenTabLitP11N14 +
      (gramNodeWeight 11 15 : ℤ) * pairsWide 380 evenTabLitP11N15 +
      (gramNodeWeight 11 16 : ℤ) * pairsWide 380 evenTabLitP11N16 +
      (gramNodeWeight 11 17 : ℤ) * pairsWide 380 evenTabLitP11N17 +
      (gramNodeWeight 11 18 : ℤ) * pairsWide 380 evenTabLitP11N18 +
      (gramNodeWeight 11 19 : ℤ) * pairsWide 380 evenTabLitP11N19 +
      (gramNodeWeight 11 20 : ℤ) * pairsWide 380 evenTabLitP11N20 +
      (gramNodeWeight 11 21 : ℤ) * pairsWide 380 evenTabLitP11N21 +
      (gramNodeWeight 11 22 : ℤ) * pairsWide 380 evenTabLitP11N22 +
      (gramNodeWeight 11 23 : ℤ) * pairsWide 380 evenTabLitP11N23 +
      (gramNodeWeight 11 24 : ℤ) * pairsWide 380 evenTabLitP11N24 +
      (gramNodeWeight 11 25 : ℤ) * pairsWide 380 evenTabLitP11N25 +
      (gramNodeWeight 11 26 : ℤ) * pairsWide 380 evenTabLitP11N26 +
      (gramNodeWeight 11 27 : ℤ) * pairsWide 380 evenTabLitP11N27 +
      (gramNodeWeight 11 28 : ℤ) * pairsWide 380 evenTabLitP11N28 +
      (gramNodeWeight 11 29 : ℤ) * pairsWide 380 evenTabLitP11N29 +
      (gramNodeWeight 11 30 : ℤ) * pairsWide 380 evenTabLitP11N30 +
      (gramNodeWeight 11 31 : ℤ) * pairsWide 380 evenTabLitP11N31 +
      zBias 256 380))

/-- The panel `11` literal for `evenTabOut`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`.
`pairsWide 380` widens the `380` signed pair slots from `128` to `256` bits before weighting. -/
theorem evenTabPanelP11 : (evenTabPanelLitP11 : ℤ) = evenTabPanelSum 11 + zBias 256 380 := by
  unfold evenTabPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [(evenTabP11N0).1, (evenTabP11N1).1, (evenTabP11N2).1, (evenTabP11N3).1,
    (evenTabP11N4).1, (evenTabP11N5).1, (evenTabP11N6).1, (evenTabP11N7).1,
    (evenTabP11N8).1, (evenTabP11N9).1, (evenTabP11N10).1, (evenTabP11N11).1,
    (evenTabP11N12).1, (evenTabP11N13).1, (evenTabP11N14).1, (evenTabP11N15).1,
    (evenTabP11N16).1, (evenTabP11N17).1, (evenTabP11N18).1, (evenTabP11N19).1,
    (evenTabP11N20).1, (evenTabP11N21).1, (evenTabP11N22).1, (evenTabP11N23).1,
    (evenTabP11N24).1, (evenTabP11N25).1, (evenTabP11N26).1, (evenTabP11N27).1,
    (evenTabP11N28).1, (evenTabP11N29).1, (evenTabP11N30).1, (evenTabP11N31).1]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
