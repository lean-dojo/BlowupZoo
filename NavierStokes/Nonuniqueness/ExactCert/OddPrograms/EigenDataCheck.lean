/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenDataRows
public import CAS.Numerics.Tactic
meta import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenDataRows

/-!
# The numerators of the eigenfunction, in the rows of the row program

## Motivation

Are the stored rows of the eigenfunction the numbers of the authors' file?

## The idea

The kernel decodes each of the 135000 words of the radial, the swirl and the pressure array and
compares it with its slot: the word is finite, it lies on the grid (`2^127` for the velocity,
`2^127` for the pressure), and the slot is its numerator.

## Main results

* `eigenVelocityWords_check`, `eigenPressureWords_check` (one example, the eigenfunction of the
  November data).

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

/-- The radial and swirl rows of the eigenfunction hold the exact numerators on the grid `2^127` of
its stored words, in signed 224-bit slots. -/
theorem eigenVelocityWords_check :
    fieldWordsCheck 224 127 300 150 Data.Eigenpair.field eigenRad eigenSw = true := by
  cega [fast]

/-- The pressure rows of the eigenfunction hold the exact numerators on the grid `2^127` of its
stored words, in signed 224-bit slots. -/
theorem eigenPressureWords_check :
    pressureWordsCheck 224 127 300 150 Data.Eigenpair.field eigenPr = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
