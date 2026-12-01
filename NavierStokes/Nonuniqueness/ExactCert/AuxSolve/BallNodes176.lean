/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes164

/-!
# The nodes 0 to 7 of the panel 44 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `44`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `164` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 44 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1408 : ℕ := kernel_nat% (solveBallGroup 44 0)

/-- At the node `0` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1408 : solveBallRowsCheck 44 0 solveBallTab1408 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1408 : ℕ :=
  kernel_nat% (solveBallBlock 44 0 solveBallTab1408)

/-- At the node `0` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1408 :
    solveBallOutputCheck 44 0 solveBallTab1408 solveBallNodeOut1408 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1409 : ℕ := kernel_nat% (solveBallGroup 44 1)

/-- At the node `1` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1409 : solveBallRowsCheck 44 1 solveBallTab1409 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1409 : ℕ :=
  kernel_nat% (solveBallBlock 44 1 solveBallTab1409)

/-- At the node `1` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1409 :
    solveBallOutputCheck 44 1 solveBallTab1409 solveBallNodeOut1409 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1410 : ℕ := kernel_nat% (solveBallGroup 44 2)

/-- At the node `2` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1410 : solveBallRowsCheck 44 2 solveBallTab1410 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1410 : ℕ :=
  kernel_nat% (solveBallBlock 44 2 solveBallTab1410)

/-- At the node `2` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1410 :
    solveBallOutputCheck 44 2 solveBallTab1410 solveBallNodeOut1410 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1411 : ℕ := kernel_nat% (solveBallGroup 44 3)

/-- At the node `3` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1411 : solveBallRowsCheck 44 3 solveBallTab1411 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1411 : ℕ :=
  kernel_nat% (solveBallBlock 44 3 solveBallTab1411)

/-- At the node `3` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1411 :
    solveBallOutputCheck 44 3 solveBallTab1411 solveBallNodeOut1411 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1412 : ℕ := kernel_nat% (solveBallGroup 44 4)

/-- At the node `4` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1412 : solveBallRowsCheck 44 4 solveBallTab1412 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1412 : ℕ :=
  kernel_nat% (solveBallBlock 44 4 solveBallTab1412)

/-- At the node `4` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1412 :
    solveBallOutputCheck 44 4 solveBallTab1412 solveBallNodeOut1412 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1413 : ℕ := kernel_nat% (solveBallGroup 44 5)

/-- At the node `5` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1413 : solveBallRowsCheck 44 5 solveBallTab1413 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1413 : ℕ :=
  kernel_nat% (solveBallBlock 44 5 solveBallTab1413)

/-- At the node `5` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1413 :
    solveBallOutputCheck 44 5 solveBallTab1413 solveBallNodeOut1413 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1414 : ℕ := kernel_nat% (solveBallGroup 44 6)

/-- At the node `6` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1414 : solveBallRowsCheck 44 6 solveBallTab1414 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1414 : ℕ :=
  kernel_nat% (solveBallBlock 44 6 solveBallTab1414)

/-- At the node `6` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1414 :
    solveBallOutputCheck 44 6 solveBallTab1414 solveBallNodeOut1414 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1415 : ℕ := kernel_nat% (solveBallGroup 44 7)

/-- At the node `7` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1415 : solveBallRowsCheck 44 7 solveBallTab1415 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1415 : ℕ :=
  kernel_nat% (solveBallBlock 44 7 solveBallTab1415)

/-- At the node `7` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1415 :
    solveBallOutputCheck 44 7 solveBallTab1415 solveBallNodeOut1415 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
