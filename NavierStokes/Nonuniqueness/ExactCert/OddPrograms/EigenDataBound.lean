/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenDataRows
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.Bounds
public import CAS.Numerics.Tactic

/-!
# The sizes of the numerators of the eigenfunction, in the rows of the row program

## Motivation

How large are the numerators in the stored rows of the eigenfunction? The first stages of the
row program add them up against words, and the sums have to fit their slots.

## The idea

The kernel reads each of the 135000 signed slots of the radial, the swirl and the pressure rows
and compares it with a power of two: `2^119` for the velocity, `2^119` for the pressure.

## Main results

* `eigenVelocityBound_check`, `eigenPressureBound_check` (one example, the eigenfunction of the
  November data).

## Relations

The check is `OddFields.rowsBoundCheck` (`ExactCert/OddFields/Bounds.lean`), which reads two
families of rows; for the pressure both are the pressure rows. With the checks of the words
(`EigenDataCheck.lean`) the rows have `OddFields.FieldRows` and `PressureRows`
(`DataSound.lean`).

## What stays open

Nothing beyond the checks.

Written by `Computation/Exact/generate-odd-program-rows.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics NavierStokes.Nonuniqueness.Exact NavierStokes.Nonuniqueness.Exact.OddFields

/-- The numerators of the radial and swirl rows of the eigenfunction are at most `2^119` in absolute
value. -/
theorem eigenVelocityBound_check :
    rowsBoundCheck 224 300 (2 ^ 119) eigenRad eigenSw = true := by
  cega [fast]

/-- The numerators of the pressure rows of the eigenfunction are at most `2^119` in absolute
value. -/
theorem eigenPressureBound_check :
    rowsBoundCheck 224 300 (2 ^ 119) eigenPr eigenPr = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.OddPrograms
