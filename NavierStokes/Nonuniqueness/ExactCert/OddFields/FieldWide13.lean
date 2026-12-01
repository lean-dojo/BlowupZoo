/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows
public import CAS.Numerics.Tactic
meta import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows

/-!
# The numerators of the November odd inverse field 13

## Motivation

Are the stored rows of the odd inverse field `13` the numbers of the authors' file?

## The idea

The kernel decodes each of the 90000 words of the radial and the swirl array and compares
it with its slot: the word is finite, it lies on the grid `2^111`, and the slot is its numerator.

## Main results

* `fieldWords_check13` (one example, field `13` of the November data).

## Relations

The check is `fieldWordsCheck` of `ExactCert/Interaction/WordRows.lean`. `Fields.lean` turns the
25 checks into the coefficients of `November.rawInverseOdd j`.

## What stays open

Nothing beyond the check. Written by `Computation/Exact/generate-odd-field-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.Exact

/-- The radial and swirl rows of field `13` hold the exact numerators on the grid `2^111` of
the words of `phi_odd/up_phi_13.mat`, in signed 186-bit slots. -/
theorem fieldWords_check13 :
    fieldWordsCheck 186 111 300 150 (Data.InverseOdd.field 13) (rad 13) (sw 13) = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.OddFields
