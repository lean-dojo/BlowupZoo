/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenWideRows
public import CAS.Numerics.Tactic
meta import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenWideRows

/-!
# The numerators of the November eigenfunction

## Motivation

Are the stored rows `eigenRad`, `eigenSw` of the eigenfunction the numbers of the authors' file
`up_eig.mat`, which hold the raw eigenfunction behind `d₀` in (4.82) of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, p. 43)?

## The idea

The kernel decodes each of the 90000 words of the radial and the swirl array and compares
it with its slot: the word is finite, it lies on the grid `2^127`, and the slot is its numerator.

## Main results

* `eigenFieldWords_check` (one example, the eigenfunction of the November data).

## Relations

The check is `fieldWordsCheck` of `ExactCert/Interaction/WordRows.lean`. `EigenFields.lean` turns
it into the coefficients of `November.rawEigenfunction`. The twins for the 25 odd inverse fields
are `FieldWide‹j›.lean`.

## What stays open

Nothing beyond the check. Written by `Computation/Exact/generate-odd-field-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.Exact

/-- The radial and swirl rows of the eigenfunction hold the exact numerators on the grid
`2^127` of the words of `up_eig.mat`, in signed 202-bit slots. -/
theorem eigenFieldWords_check :
    fieldWordsCheck 202 127 300 150 Data.Eigenpair.field eigenRad eigenSw = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.OddFields
