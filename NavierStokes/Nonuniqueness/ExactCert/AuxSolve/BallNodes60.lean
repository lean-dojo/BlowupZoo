/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes48

/-!
# The nodes 0 to 7 of the panel 15 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `15`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `48` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 15 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `0` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab480 : ℕ := kernel_nat% (solveBallGroup 15 0)

/-- At the node `0` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node480 : solveBallRowsCheck 15 0 solveBallTab480 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut480 : ℕ :=
  kernel_nat% (solveBallBlock 15 0 solveBallTab480)

/-- At the node `0` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node480 :
    solveBallOutputCheck 15 0 solveBallTab480 solveBallNodeOut480 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab481 : ℕ := kernel_nat% (solveBallGroup 15 1)

/-- At the node `1` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node481 : solveBallRowsCheck 15 1 solveBallTab481 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut481 : ℕ :=
  kernel_nat% (solveBallBlock 15 1 solveBallTab481)

/-- At the node `1` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node481 :
    solveBallOutputCheck 15 1 solveBallTab481 solveBallNodeOut481 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab482 : ℕ := kernel_nat% (solveBallGroup 15 2)

/-- At the node `2` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node482 : solveBallRowsCheck 15 2 solveBallTab482 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut482 : ℕ :=
  kernel_nat% (solveBallBlock 15 2 solveBallTab482)

/-- At the node `2` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node482 :
    solveBallOutputCheck 15 2 solveBallTab482 solveBallNodeOut482 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab483 : ℕ := kernel_nat% (solveBallGroup 15 3)

/-- At the node `3` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node483 : solveBallRowsCheck 15 3 solveBallTab483 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut483 : ℕ :=
  kernel_nat% (solveBallBlock 15 3 solveBallTab483)

/-- At the node `3` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node483 :
    solveBallOutputCheck 15 3 solveBallTab483 solveBallNodeOut483 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab484 : ℕ := kernel_nat% (solveBallGroup 15 4)

/-- At the node `4` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node484 : solveBallRowsCheck 15 4 solveBallTab484 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut484 : ℕ :=
  kernel_nat% (solveBallBlock 15 4 solveBallTab484)

/-- At the node `4` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node484 :
    solveBallOutputCheck 15 4 solveBallTab484 solveBallNodeOut484 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab485 : ℕ := kernel_nat% (solveBallGroup 15 5)

/-- At the node `5` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node485 : solveBallRowsCheck 15 5 solveBallTab485 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut485 : ℕ :=
  kernel_nat% (solveBallBlock 15 5 solveBallTab485)

/-- At the node `5` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node485 :
    solveBallOutputCheck 15 5 solveBallTab485 solveBallNodeOut485 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab486 : ℕ := kernel_nat% (solveBallGroup 15 6)

/-- At the node `6` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node486 : solveBallRowsCheck 15 6 solveBallTab486 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut486 : ℕ :=
  kernel_nat% (solveBallBlock 15 6 solveBallTab486)

/-- At the node `6` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node486 :
    solveBallOutputCheck 15 6 solveBallTab486 solveBallNodeOut486 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab487 : ℕ := kernel_nat% (solveBallGroup 15 7)

/-- At the node `7` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node487 : solveBallRowsCheck 15 7 solveBallTab487 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut487 : ℕ :=
  kernel_nat% (solveBallBlock 15 7 solveBallTab487)

/-- At the node `7` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node487 :
    solveBallOutputCheck 15 7 solveBallTab487 solveBallNodeOut487 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
