/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryWideRows
public import CAS.Numerics.Tactic
meta import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryWideRows

/-!
# The numerators of the trial of (4.87) of the November data

## Motivation

Are the stored rows `auxiliaryRad`, `auxiliarySw` the numbers of the authors' file `up_w.mat`,
which hold the trial `w̄` of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1,
p. 43)?

## The idea

The kernel decodes each of the 90000 words of the radial and the swirl array and compares
it with its slot: the word is finite, it lies on the grid `2^111`, and the slot is its numerator.

## Main results

* `auxiliaryFieldWords_check` (one example, the trial of the November data).

## Relations

The check is `fieldWordsCheck` of `ExactCert/Interaction/WordRows.lean`. `AuxiliaryFields.lean`
turns it into the coefficients of `November.rawAuxiliary`. The twins are `FieldWide‹j›.lean`
for the 25 odd inverse fields and `EigenFieldWide.lean` for the eigenfunction.

## What stays open

Nothing beyond the check. Written by `Computation/Exact/generate-odd-field-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.Exact

/-- The radial and swirl rows of the trial hold the exact numerators on the grid `2^111` of the
words of `up_w.mat`, in signed 186-bit slots. -/
theorem auxiliaryFieldWords_check :
    fieldWordsCheck 186 111 300 150 Data.Auxiliary.field auxiliaryRad auxiliarySw = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.OddFields
