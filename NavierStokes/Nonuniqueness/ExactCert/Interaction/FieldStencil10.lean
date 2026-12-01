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
# The data rows of the November even inverse field 10

## Motivation

Do the stored rows of field `10` have the sizes and the polar rows that the certificate assumes?

## The idea

One finite check in the kernel: every row fits its slots, every numerator is at most `dataBound`,
and each polar row is the stencil `-(6 c_m + (2m+1) c_{m-1} - (2m+3) c_{m+1})` of the radial rows,
which is the divergence relation of the authors' loader.

## Main results

* `fieldRows_check10` (one example, field `10` of the November data).

## Relations

The check is level 8's `FiniteRank.fieldRowsCheck`. `Fields.lean` turns it into `FieldRows`.

## What stays open

Nothing beyond the check. Written by `Computation/Exact/generate-interaction.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank

/-- The 300 radial and swirl rows and 301 polar rows of field `10` fit 150 signed 186-bit slots,
have absolute entries at most `dataBound`, and satisfy the polar stencil of the radial coefficients.
-/
theorem fieldRows_check10 :
    fieldRowsCheck 300 150 186 dataBound (rad 10) (pol 10) (sw 10) = true := by
  cega [fast]

end NavierStokes.Nonuniqueness.Exact.Interaction
