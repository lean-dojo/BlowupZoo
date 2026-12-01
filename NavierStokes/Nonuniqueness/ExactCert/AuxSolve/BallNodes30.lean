/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes18

/-!
# The nodes 16 to 23 of the panel 7 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `7`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `18` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 7 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab240 : ℕ := kernel_nat% (solveBallGroup 7 16)

/-- At the node `16` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node240 : solveBallRowsCheck 7 16 solveBallTab240 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut240 : ℕ :=
  kernel_nat% (solveBallBlock 7 16 solveBallTab240)

/-- At the node `16` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node240 :
    solveBallOutputCheck 7 16 solveBallTab240 solveBallNodeOut240 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab241 : ℕ := kernel_nat% (solveBallGroup 7 17)

/-- At the node `17` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node241 : solveBallRowsCheck 7 17 solveBallTab241 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut241 : ℕ :=
  kernel_nat% (solveBallBlock 7 17 solveBallTab241)

/-- At the node `17` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node241 :
    solveBallOutputCheck 7 17 solveBallTab241 solveBallNodeOut241 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab242 : ℕ := kernel_nat% (solveBallGroup 7 18)

/-- At the node `18` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node242 : solveBallRowsCheck 7 18 solveBallTab242 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut242 : ℕ :=
  kernel_nat% (solveBallBlock 7 18 solveBallTab242)

/-- At the node `18` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node242 :
    solveBallOutputCheck 7 18 solveBallTab242 solveBallNodeOut242 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab243 : ℕ := kernel_nat% (solveBallGroup 7 19)

/-- At the node `19` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node243 : solveBallRowsCheck 7 19 solveBallTab243 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut243 : ℕ :=
  kernel_nat% (solveBallBlock 7 19 solveBallTab243)

/-- At the node `19` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node243 :
    solveBallOutputCheck 7 19 solveBallTab243 solveBallNodeOut243 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab244 : ℕ := kernel_nat% (solveBallGroup 7 20)

/-- At the node `20` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node244 : solveBallRowsCheck 7 20 solveBallTab244 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut244 : ℕ :=
  kernel_nat% (solveBallBlock 7 20 solveBallTab244)

/-- At the node `20` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node244 :
    solveBallOutputCheck 7 20 solveBallTab244 solveBallNodeOut244 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab245 : ℕ := kernel_nat% (solveBallGroup 7 21)

/-- At the node `21` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node245 : solveBallRowsCheck 7 21 solveBallTab245 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut245 : ℕ :=
  kernel_nat% (solveBallBlock 7 21 solveBallTab245)

/-- At the node `21` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node245 :
    solveBallOutputCheck 7 21 solveBallTab245 solveBallNodeOut245 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab246 : ℕ := kernel_nat% (solveBallGroup 7 22)

/-- At the node `22` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node246 : solveBallRowsCheck 7 22 solveBallTab246 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut246 : ℕ :=
  kernel_nat% (solveBallBlock 7 22 solveBallTab246)

/-- At the node `22` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node246 :
    solveBallOutputCheck 7 22 solveBallTab246 solveBallNodeOut246 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab247 : ℕ := kernel_nat% (solveBallGroup 7 23)

/-- At the node `23` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node247 : solveBallRowsCheck 7 23 solveBallTab247 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut247 : ℕ :=
  kernel_nat% (solveBallBlock 7 23 solveBallTab247)

/-- At the node `23` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node247 :
    solveBallOutputCheck 7 23 solveBallTab247 solveBallNodeOut247 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
