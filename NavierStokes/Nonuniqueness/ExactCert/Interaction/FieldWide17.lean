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
# The numerators and coefficient sums of the November even inverse field 17

## Motivation

Are the stored rows of field `17` the numbers of the authors' file?

## The idea

The kernel decodes each of the 90000 words of the radial and the swirl array and compares it with
its slot: the word is finite, it lies on the grid `2^103`, and the slot is its numerator. A second
check adds up the weighted absolute numerators.

## Main results

* `fieldWords_check17`, `coeffSum_check17` (one example, field `17` of the November data).

## Relations

The checks are `fieldWordsCheck` of `WordRows.lean` and level 8's `coeffSumCheck`. `Fields.lean`
turns them into `FieldRows`.

## What stays open

Nothing beyond the two checks. Written by `Computation/Exact/generate-interaction.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open CAS.Numerics NavierStokes.Nonuniqueness.Exact NavierStokes.Nonuniqueness.FiniteRank

/-- The radial and swirl rows of field `17` hold the exact numerators on the grid `2^103` of the
words of `phi_even/UP_phi_17.mat`, in signed 186-bit slots. -/
theorem fieldWords_check17 :
    fieldWordsCheck 186 103 300 150 (Data.InverseEven.field 17) (rad 17) (sw 17) = true := by
  cega [fast]

/-- For field `17`, each of the radial, polar and swirl arrays has weighted absolute numerator sum
at most `coeffBound`, with the weights `2m + 2`. -/
theorem coeffSum_check17 :
    coeffSumCheck 300 150 186 coeffBound (rad 17) (pol 17) (sw 17) = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.Interaction
