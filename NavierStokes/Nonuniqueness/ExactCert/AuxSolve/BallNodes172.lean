/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes160

/-!
# The nodes 0 to 7 of the panel 43 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `43`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `160` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 43 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1376 : ℕ := kernel_nat% (solveBallGroup 43 0)

/-- At the node `0` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1376 : solveBallRowsCheck 43 0 solveBallTab1376 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1376 : ℕ :=
  kernel_nat% (solveBallBlock 43 0 solveBallTab1376)

/-- At the node `0` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1376 :
    solveBallOutputCheck 43 0 solveBallTab1376 solveBallNodeOut1376 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1377 : ℕ := kernel_nat% (solveBallGroup 43 1)

/-- At the node `1` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1377 : solveBallRowsCheck 43 1 solveBallTab1377 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1377 : ℕ :=
  kernel_nat% (solveBallBlock 43 1 solveBallTab1377)

/-- At the node `1` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1377 :
    solveBallOutputCheck 43 1 solveBallTab1377 solveBallNodeOut1377 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1378 : ℕ := kernel_nat% (solveBallGroup 43 2)

/-- At the node `2` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1378 : solveBallRowsCheck 43 2 solveBallTab1378 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1378 : ℕ :=
  kernel_nat% (solveBallBlock 43 2 solveBallTab1378)

/-- At the node `2` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1378 :
    solveBallOutputCheck 43 2 solveBallTab1378 solveBallNodeOut1378 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1379 : ℕ := kernel_nat% (solveBallGroup 43 3)

/-- At the node `3` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1379 : solveBallRowsCheck 43 3 solveBallTab1379 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1379 : ℕ :=
  kernel_nat% (solveBallBlock 43 3 solveBallTab1379)

/-- At the node `3` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1379 :
    solveBallOutputCheck 43 3 solveBallTab1379 solveBallNodeOut1379 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1380 : ℕ := kernel_nat% (solveBallGroup 43 4)

/-- At the node `4` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1380 : solveBallRowsCheck 43 4 solveBallTab1380 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1380 : ℕ :=
  kernel_nat% (solveBallBlock 43 4 solveBallTab1380)

/-- At the node `4` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1380 :
    solveBallOutputCheck 43 4 solveBallTab1380 solveBallNodeOut1380 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1381 : ℕ := kernel_nat% (solveBallGroup 43 5)

/-- At the node `5` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1381 : solveBallRowsCheck 43 5 solveBallTab1381 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1381 : ℕ :=
  kernel_nat% (solveBallBlock 43 5 solveBallTab1381)

/-- At the node `5` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1381 :
    solveBallOutputCheck 43 5 solveBallTab1381 solveBallNodeOut1381 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1382 : ℕ := kernel_nat% (solveBallGroup 43 6)

/-- At the node `6` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1382 : solveBallRowsCheck 43 6 solveBallTab1382 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1382 : ℕ :=
  kernel_nat% (solveBallBlock 43 6 solveBallTab1382)

/-- At the node `6` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1382 :
    solveBallOutputCheck 43 6 solveBallTab1382 solveBallNodeOut1382 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1383 : ℕ := kernel_nat% (solveBallGroup 43 7)

/-- At the node `7` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1383 : solveBallRowsCheck 43 7 solveBallTab1383 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1383 : ℕ :=
  kernel_nat% (solveBallBlock 43 7 solveBallTab1383)

/-- At the node `7` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1383 :
    solveBallOutputCheck 43 7 solveBallTab1383 solveBallNodeOut1383 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
