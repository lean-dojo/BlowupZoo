/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberNumerators
public import NavierStokes.Nonuniqueness.Ball.QGram.FieldRowsData
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberNumerators
public meta import NavierStokes.Nonuniqueness.Ball.QGram.FieldRowsData

/-!
# The three tests of the rows of the fields for the November eigenvectors

## Motivation

The error bound of the rows of the frame components of the retained eigenfunctions of Hou, Wang
and Yang (arXiv:2509.25116v3, Section 6.3, pp. 63-64) needs three sums over the ball modes and a
bound of the coefficients. Do the eigenvectors of `eig.mat` have them, and with which numbers?

## The idea

The kernel evaluates the three tests of `RowPrograms.lean` on the numerators of the eigenvectors
and level 8's tables of the modes: all coefficients are at most `2¹⁶³`; for every field the two
weighted sums of the numerators are below their bounds; the sum of the weights of the modes is
below its bound. The bounds are the smallest integers that pass.

## Main results

All for one example, the eigenvectors of the November data.

* `evenPsiCw_check`, `evenPsiSums_check` (`15.52`, `5555`), `evenPsiWeight_check` (`78961541`).
* `oddPsiCw_check`, `oddPsiSums_check` (`2.85`, `1287`), `oddPsiWeight_check` (`79892509`).

## Relations

`cwRowOk`, `fieldSumsOk`, `weightSumOk` are of `Exact/Forcing/RowPrograms.lean`, and
`abs_le_of_cwRowOk`, `sums_le_of_fieldSumsOk`, `sum_le_of_weightSumOk` of
`Exact/Forcing/FieldRows.lean` say what they give. `evenWU`, `oddWU` are level 8's stored weights
(`Ball/QGram/FieldRowsData.lean`), `evenAmp`, `oddAmp` its amplitude bounds
(`Ball/QMatrix/EvenModeBounds.lean`, `OddModeBounds.lean`). Level 8's tests for its own
eigenvectors are `evenFieldSum_check`, `oddFieldSum_check` (`55.14`, `19740` and `10.07`, `4566`).
`Exact/Forcing/NovemberFieldRows.lean` uses the six tests.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-psi-data.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

/-- Every coefficient `2 ^ 160 C w` of an even mode in a field of the November eigenvectors is at
most `2 ^ 163` in absolute value. -/
theorem evenPsiCw_check : ∀ k : Fin 1257,
    cwRowOk (rowCw evenRadialMode evenPsiNum) 18 k = true := by
  cega [fast, batch := 64]

/-- For each of the `18` even fields of the November eigenvectors, the sum `∑ₖ |N| W l` over the
modes is at most `1552 / 100 · 2 ^ 160` and the sum `∑ₖ |N| W a (l + 1)` is at most
`5555 · 2 ^ 180`, with the numerators `N` of the coordinates and level 8's weights `W`, amplitude
bounds `a` and degrees `l` of the modes. -/
theorem evenPsiSums_check : ∀ a : Fin 18,
    fieldSumsOk evenPsiNum 1257 evenWU evenAmp (fun k ↦ (evenRadialMode k).degree)
      1552 5555 a = true := by
  cega [batch := 18]

/-- The sum `∑ₖ W a (l + 1)` over the `1257` even modes is at most `78961541 · 2 ^ 84`. No
eigenvector enters. -/
theorem evenPsiWeight_check :
    weightSumOk 1257 evenWU evenAmp (fun k ↦ (evenRadialMode k).degree) 78961541 = true := by
  cega

/-- Every coefficient `2 ^ 160 C w` of an odd mode in a field of the November eigenvectors is at
most `2 ^ 163` in absolute value. -/
theorem oddPsiCw_check : ∀ k : Fin 1260,
    cwRowOk (rowCw oddRadialMode oddPsiNum) 25 k = true := by
  cega [fast, batch := 64]

/-- For each of the `25` odd fields of the November eigenvectors, the sum `∑ₖ |N| W l` over the
modes is at most `285 / 100 · 2 ^ 160` and the sum `∑ₖ |N| W a (l + 1)` is at most
`1287 · 2 ^ 180`, with the numerators `N` of the coordinates and level 8's weights `W`, amplitude
bounds `a` and degrees `l` of the modes. -/
theorem oddPsiSums_check : ∀ a : Fin 25,
    fieldSumsOk oddPsiNum 1260 oddWU oddAmp (fun k ↦ (oddRadialMode k).degree)
      285 1287 a = true := by
  cega [batch := 25]

/-- The sum `∑ₖ W a (l + 1)` over the `1260` odd modes is at most `79892509 · 2 ^ 84`. No
eigenvector enters. -/
theorem oddPsiWeight_check :
    weightSumOk 1260 oddWU oddAmp (fun k ↦ (oddRadialMode k).degree) 79892509 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
