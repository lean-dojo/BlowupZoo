/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Kernel

/-!
# The data rows of the interaction program are the rows of the November fields

## Motivation

The program `kernel` reads its data from three large literals. Are these the rows `cat` of the
18 fields?

## The idea

The kernel reads every row of each literal and compares it with `cat A m`, the wide rows of the
fields side by side: 300 radial, 301 polar and 300 swirl rows, each one comparison of two
natural numbers.

## Main results

* `catLit0_check`, `catLit1_check`, `catLit2_check` (one example, the November data): every data
  row of the program is `cat A m`.

## Relations

Level 8 has the same three checks for `evenKernel`
(`FiniteRank.EvenInteraction.evenCatLit0_check`). The moment row of `kernel` is that of
`evenKernel`, with level 8's check `evenMomentLit_check`.

## What stays open

Nothing here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Interaction

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank.Laurent

set_option Elab.async false

/-- All 300 radial rows of the program are the side-by-side rows of the 18 fields. -/
theorem catLit0_check : ∀ m < 300, kernel.data 0 m = cat 0 m := by
  cega

/-- All 301 polar rows of the program are the side-by-side rows of the 18 fields. -/
theorem catLit1_check : ∀ m < 301, kernel.data 1 m = cat 1 m := by
  cega

/-- All 300 swirl rows of the program are the side-by-side rows of the 18 fields. -/
theorem catLit2_check : ∀ m < 300, kernel.data 2 m = cat 2 m := by
  cega

end NavierStokes.Nonuniqueness.Exact.Interaction
