/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Bounds
public import CAS.Numerics.Tactic
meta import NavierStokes.Nonuniqueness.ExactCert.Interaction.Bounds

/-!
# The numerators and coefficient sums of the November even inverse field 5

## Motivation

Are the stored rows of field `5` the numbers of the authors' file?

## The idea

The kernel decodes each of the 90000 words of the radial and the swirl array and compares it with
its slot: the word is finite, it lies on the grid `2^103`, and the slot is its numerator. A second
check adds up the weighted absolute numerators.

## Main results

* `fieldWords_check05`, `coeffSum_check05` (one example, field `5` of the November data).

## Relations

The checks are `fieldWordsCheck` of `WordRows.lean` and level 8's `coeffSumCheck`. `Fields.lean`
turns them into `FieldRows`.

## What stays open

Nothing beyond the two checks. Written by `Computation/Exact/generate-interaction.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open CAS.Numerics NavierStokes.Nonuniqueness.Exact NavierStokes.Nonuniqueness.FiniteRank

/-- The radial and swirl rows of field `5` hold the exact numerators on the grid `2^103` of the
words of `phi_even/UP_phi_5.mat`, in signed 186-bit slots. -/
theorem fieldWords_check05 :
    fieldWordsCheck 186 103 300 150 (Data.InverseEven.field 5) (rad 5) (sw 5) = true := by
  cega [fast]

/-- For field `5`, each of the radial, polar and swirl arrays has weighted absolute numerator sum at
most `coeffBound`, with the weights `2m + 2`. -/
theorem coeffSum_check05 :
    coeffSumCheck 300 150 186 coeffBound (rad 5) (pol 5) (sw 5) = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.Interaction
