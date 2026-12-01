/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows
public import CAS.Numerics.Tactic
meta import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.DataRows

/-!
# The numerators of field `22`, in the rows of the row program

## Motivation

Are the stored rows of field `22` the numbers of the authors' file?

## The idea

The kernel decodes each of the 135000 words of the radial, the swirl and the pressure array and
compares it with its slot: the word is finite, it lies on the grid (`2^111` for the velocity,
`2^111` for the pressure), and the slot is its numerator.

## Main results

* `velocityWords_check22`, `pressureWords_check22` (one example, field `22` of the November
  data).

## Relations

The checks are `fieldWordsCheck` (`ExactCert/Interaction/WordRows.lean`) and
`pressureWordsCheck` (`DataPrograms.lean`).

## What stays open

Nothing beyond the checks.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics NavierStokes.Nonuniqueness.Exact

/-- The radial and swirl rows of field `22` hold the exact numerators on the grid `2^111` of its
stored words, in signed 224-bit slots. -/
theorem velocityWords_check22 :
    fieldWordsCheck 224 111 300 150 (Data.InverseOdd.field 22) (rad 22) (sw 22) = true := by
  cega [fast]

/-- The pressure rows of field `22` hold the exact numerators on the grid `2^111` of its stored
words, in signed 224-bit slots. -/
theorem pressureWords_check22 :
    pressureWordsCheck 224 111 300 150 (Data.InverseOdd.field 22) (pr 22) = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
