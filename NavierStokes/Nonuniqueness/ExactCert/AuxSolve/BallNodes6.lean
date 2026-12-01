/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The nodes 16 to 23 of the panel 1 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `1`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.

## Main results

For each node `n = 32 · 1 + i`, `16 ≤ i ≤ 23` (one example each): the literals
`solveBallTab{n}` and `solveBallNodeOut{n}` with the checks `solveBallRowsCheck_node{n}` and
`solveBallOutputCheck_node{n}`.

## Relations

`solveBallGroup`, `solveBallRowsCheck`, `solveBallBlock`, `solveBallOutputCheck` are of
`BallNodeCheck.lean`, the programs behind them of `BallBlockPrograms.lean`, and `kernel_nat%`
of `Upstream/SymLean/Numerics/KernelLiteral.lean`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-solve-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `16` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab48 : ℕ := kernel_nat% (solveBallGroup 1 16)

/-- At the node `16` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node48 : solveBallRowsCheck 1 16 solveBallTab48 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut48 : ℕ :=
  kernel_nat% (solveBallBlock 1 16 solveBallTab48)

/-- At the node `16` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node48 :
    solveBallOutputCheck 1 16 solveBallTab48 solveBallNodeOut48 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab49 : ℕ := kernel_nat% (solveBallGroup 1 17)

/-- At the node `17` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node49 : solveBallRowsCheck 1 17 solveBallTab49 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut49 : ℕ :=
  kernel_nat% (solveBallBlock 1 17 solveBallTab49)

/-- At the node `17` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node49 :
    solveBallOutputCheck 1 17 solveBallTab49 solveBallNodeOut49 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab50 : ℕ := kernel_nat% (solveBallGroup 1 18)

/-- At the node `18` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node50 : solveBallRowsCheck 1 18 solveBallTab50 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut50 : ℕ :=
  kernel_nat% (solveBallBlock 1 18 solveBallTab50)

/-- At the node `18` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node50 :
    solveBallOutputCheck 1 18 solveBallTab50 solveBallNodeOut50 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab51 : ℕ := kernel_nat% (solveBallGroup 1 19)

/-- At the node `19` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node51 : solveBallRowsCheck 1 19 solveBallTab51 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut51 : ℕ :=
  kernel_nat% (solveBallBlock 1 19 solveBallTab51)

/-- At the node `19` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node51 :
    solveBallOutputCheck 1 19 solveBallTab51 solveBallNodeOut51 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab52 : ℕ := kernel_nat% (solveBallGroup 1 20)

/-- At the node `20` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node52 : solveBallRowsCheck 1 20 solveBallTab52 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut52 : ℕ :=
  kernel_nat% (solveBallBlock 1 20 solveBallTab52)

/-- At the node `20` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node52 :
    solveBallOutputCheck 1 20 solveBallTab52 solveBallNodeOut52 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab53 : ℕ := kernel_nat% (solveBallGroup 1 21)

/-- At the node `21` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node53 : solveBallRowsCheck 1 21 solveBallTab53 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut53 : ℕ :=
  kernel_nat% (solveBallBlock 1 21 solveBallTab53)

/-- At the node `21` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node53 :
    solveBallOutputCheck 1 21 solveBallTab53 solveBallNodeOut53 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab54 : ℕ := kernel_nat% (solveBallGroup 1 22)

/-- At the node `22` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node54 : solveBallRowsCheck 1 22 solveBallTab54 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut54 : ℕ :=
  kernel_nat% (solveBallBlock 1 22 solveBallTab54)

/-- At the node `22` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node54 :
    solveBallOutputCheck 1 22 solveBallTab54 solveBallNodeOut54 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab55 : ℕ := kernel_nat% (solveBallGroup 1 23)

/-- At the node `23` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node55 : solveBallRowsCheck 1 23 solveBallTab55 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut55 : ℕ :=
  kernel_nat% (solveBallBlock 1 23 solveBallTab55)

/-- At the node `23` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node55 :
    solveBallOutputCheck 1 23 solveBallTab55 solveBallNodeOut55 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
