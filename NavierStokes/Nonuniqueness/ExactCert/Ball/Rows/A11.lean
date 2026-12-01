/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Programs
public import NavierStokes.Nonuniqueness.Exact.Data.Compensation
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Programs
public meta import NavierStokes.Nonuniqueness.Exact.Data.Compensation

/-!
# The coefficient rows of the entry `Q_11` of the November compensation matrix

## Motivation

Are the stored coefficient rows of `Q_11` the numbers of `A11` of the authors' file
`approx_Q.mat`, with no rounding?

## The idea

The kernel decodes each of the `45000` words of the table and compares it with its slot: the
word is finite, it lies on the grid `2⁻¹²⁸`, its absolute value is at most `1`, and the slot is
its numerator.

## Main results

* `wideA11`, `wideA11_check` (one example, the table `A11` of the November data).

## Relations

The test is `wideRowCheck` of `Exact/Ball/Pairing/Programs.lean`, with its meaning in
`WordRows.lean`; the table is `Data.Compensation.a11`. `Rows.lean` collects the six tables.

## What stays open

Nothing beyond the test. Written by `Computation/Exact/generate-ball-pairing.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- The `300` coefficient rows of `A11` (`cos(2lθ)` in the angle), in slots of `222 · 150`
bits, computed during elaboration. -/
def wideA11 : ℕ :=
  computed_nat% (packSlots (222 * 150) 300 fun m ↦ wideRow Data.Compensation.a11 m)

/-- Every stored row of `A11` passes the test against the words of the table. -/
theorem wideA11_check : ∀ m : Fin 300,
    wideRowCheck (Data.Compensation.a11 m) (slot (222 * 150) m wideA11) = true := by
  cega [fast, batch := 30]

end NavierStokes.Nonuniqueness.Exact.November
