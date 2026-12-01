/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes56

/-!
# The nodes 0 to 7 of the panel 17 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `17`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `56` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 17 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab544 : ℕ := kernel_nat% (solveBallGroup 17 0)

/-- At the node `0` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node544 : solveBallRowsCheck 17 0 solveBallTab544 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut544 : ℕ :=
  kernel_nat% (solveBallBlock 17 0 solveBallTab544)

/-- At the node `0` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node544 :
    solveBallOutputCheck 17 0 solveBallTab544 solveBallNodeOut544 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab545 : ℕ := kernel_nat% (solveBallGroup 17 1)

/-- At the node `1` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node545 : solveBallRowsCheck 17 1 solveBallTab545 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut545 : ℕ :=
  kernel_nat% (solveBallBlock 17 1 solveBallTab545)

/-- At the node `1` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node545 :
    solveBallOutputCheck 17 1 solveBallTab545 solveBallNodeOut545 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab546 : ℕ := kernel_nat% (solveBallGroup 17 2)

/-- At the node `2` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node546 : solveBallRowsCheck 17 2 solveBallTab546 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut546 : ℕ :=
  kernel_nat% (solveBallBlock 17 2 solveBallTab546)

/-- At the node `2` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node546 :
    solveBallOutputCheck 17 2 solveBallTab546 solveBallNodeOut546 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab547 : ℕ := kernel_nat% (solveBallGroup 17 3)

/-- At the node `3` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node547 : solveBallRowsCheck 17 3 solveBallTab547 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut547 : ℕ :=
  kernel_nat% (solveBallBlock 17 3 solveBallTab547)

/-- At the node `3` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node547 :
    solveBallOutputCheck 17 3 solveBallTab547 solveBallNodeOut547 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab548 : ℕ := kernel_nat% (solveBallGroup 17 4)

/-- At the node `4` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node548 : solveBallRowsCheck 17 4 solveBallTab548 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut548 : ℕ :=
  kernel_nat% (solveBallBlock 17 4 solveBallTab548)

/-- At the node `4` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node548 :
    solveBallOutputCheck 17 4 solveBallTab548 solveBallNodeOut548 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab549 : ℕ := kernel_nat% (solveBallGroup 17 5)

/-- At the node `5` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node549 : solveBallRowsCheck 17 5 solveBallTab549 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut549 : ℕ :=
  kernel_nat% (solveBallBlock 17 5 solveBallTab549)

/-- At the node `5` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node549 :
    solveBallOutputCheck 17 5 solveBallTab549 solveBallNodeOut549 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab550 : ℕ := kernel_nat% (solveBallGroup 17 6)

/-- At the node `6` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node550 : solveBallRowsCheck 17 6 solveBallTab550 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut550 : ℕ :=
  kernel_nat% (solveBallBlock 17 6 solveBallTab550)

/-- At the node `6` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node550 :
    solveBallOutputCheck 17 6 solveBallTab550 solveBallNodeOut550 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab551 : ℕ := kernel_nat% (solveBallGroup 17 7)

/-- At the node `7` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node551 : solveBallRowsCheck 17 7 solveBallTab551 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut551 : ℕ :=
  kernel_nat% (solveBallBlock 17 7 solveBallTab551)

/-- At the node `7` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node551 :
    solveBallOutputCheck 17 7 solveBallTab551 solveBallNodeOut551 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
