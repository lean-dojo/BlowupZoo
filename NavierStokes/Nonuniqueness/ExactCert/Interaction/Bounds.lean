/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WideRows

/-!
# The stored bounds of the November even inverse fields

## Motivation

How large are the coefficients of the 18 fields, in the units of the certificate?

## The idea

Two numbers, computed from the stored words and checked later in the kernel: every numerator on the
grid `2^103` is at most `2^103` in absolute value, and the sums `∑ (2m + 2) |c_{m,l}|` of the
radial, polar and swirl numerators of a field are at most `coeffBound`.

## Main results

* `dataBound`, `coeffBound` (one example, the November data): the two bounds.

## Relations

`FieldStencil‹j›.lean` checks `dataBound` and `FieldWide‹j›.lean` checks `coeffBound`, for each
field. Level 8 has `FiniteRank.EvenInteraction.coeffBound` for its own fields.

## What stays open

Nothing is proved in this module. Written by `Computation/Exact/generate-interaction.py`; do not
edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

/-- The bound `2^103` of the numerators of the three arrays of every field. -/
def dataBound : ℕ := 2 ^ 103

/-- The bound of the weighted coefficient sums of every field. -/
def coeffBound : ℕ := 80989339450579242192322965959550976

end NavierStokes.Nonuniqueness.Exact.Interaction
