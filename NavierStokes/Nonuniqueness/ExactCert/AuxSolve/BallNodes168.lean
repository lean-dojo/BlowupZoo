/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes156

/-!
# The nodes 0 to 7 of the panel 42 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `42`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `156` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 42 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1344 : ℕ := kernel_nat% (solveBallGroup 42 0)

/-- At the node `0` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1344 : solveBallRowsCheck 42 0 solveBallTab1344 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1344 : ℕ :=
  kernel_nat% (solveBallBlock 42 0 solveBallTab1344)

/-- At the node `0` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1344 :
    solveBallOutputCheck 42 0 solveBallTab1344 solveBallNodeOut1344 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1345 : ℕ := kernel_nat% (solveBallGroup 42 1)

/-- At the node `1` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1345 : solveBallRowsCheck 42 1 solveBallTab1345 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1345 : ℕ :=
  kernel_nat% (solveBallBlock 42 1 solveBallTab1345)

/-- At the node `1` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1345 :
    solveBallOutputCheck 42 1 solveBallTab1345 solveBallNodeOut1345 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1346 : ℕ := kernel_nat% (solveBallGroup 42 2)

/-- At the node `2` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1346 : solveBallRowsCheck 42 2 solveBallTab1346 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1346 : ℕ :=
  kernel_nat% (solveBallBlock 42 2 solveBallTab1346)

/-- At the node `2` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1346 :
    solveBallOutputCheck 42 2 solveBallTab1346 solveBallNodeOut1346 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1347 : ℕ := kernel_nat% (solveBallGroup 42 3)

/-- At the node `3` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1347 : solveBallRowsCheck 42 3 solveBallTab1347 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1347 : ℕ :=
  kernel_nat% (solveBallBlock 42 3 solveBallTab1347)

/-- At the node `3` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1347 :
    solveBallOutputCheck 42 3 solveBallTab1347 solveBallNodeOut1347 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1348 : ℕ := kernel_nat% (solveBallGroup 42 4)

/-- At the node `4` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1348 : solveBallRowsCheck 42 4 solveBallTab1348 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1348 : ℕ :=
  kernel_nat% (solveBallBlock 42 4 solveBallTab1348)

/-- At the node `4` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1348 :
    solveBallOutputCheck 42 4 solveBallTab1348 solveBallNodeOut1348 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1349 : ℕ := kernel_nat% (solveBallGroup 42 5)

/-- At the node `5` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1349 : solveBallRowsCheck 42 5 solveBallTab1349 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1349 : ℕ :=
  kernel_nat% (solveBallBlock 42 5 solveBallTab1349)

/-- At the node `5` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1349 :
    solveBallOutputCheck 42 5 solveBallTab1349 solveBallNodeOut1349 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1350 : ℕ := kernel_nat% (solveBallGroup 42 6)

/-- At the node `6` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1350 : solveBallRowsCheck 42 6 solveBallTab1350 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1350 : ℕ :=
  kernel_nat% (solveBallBlock 42 6 solveBallTab1350)

/-- At the node `6` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1350 :
    solveBallOutputCheck 42 6 solveBallTab1350 solveBallNodeOut1350 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1351 : ℕ := kernel_nat% (solveBallGroup 42 7)

/-- At the node `7` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1351 : solveBallRowsCheck 42 7 solveBallTab1351 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1351 : ℕ :=
  kernel_nat% (solveBallBlock 42 7 solveBallTab1351)

/-- At the node `7` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1351 :
    solveBallOutputCheck 42 7 solveBallTab1351 solveBallNodeOut1351 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
