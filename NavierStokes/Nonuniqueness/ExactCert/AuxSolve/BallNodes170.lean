/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes158

/-!
# The nodes 16 to 23 of the panel 42 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `158` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 42 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1360 : ℕ := kernel_nat% (solveBallGroup 42 16)

/-- At the node `16` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1360 : solveBallRowsCheck 42 16 solveBallTab1360 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1360 : ℕ :=
  kernel_nat% (solveBallBlock 42 16 solveBallTab1360)

/-- At the node `16` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1360 :
    solveBallOutputCheck 42 16 solveBallTab1360 solveBallNodeOut1360 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1361 : ℕ := kernel_nat% (solveBallGroup 42 17)

/-- At the node `17` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1361 : solveBallRowsCheck 42 17 solveBallTab1361 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1361 : ℕ :=
  kernel_nat% (solveBallBlock 42 17 solveBallTab1361)

/-- At the node `17` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1361 :
    solveBallOutputCheck 42 17 solveBallTab1361 solveBallNodeOut1361 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1362 : ℕ := kernel_nat% (solveBallGroup 42 18)

/-- At the node `18` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1362 : solveBallRowsCheck 42 18 solveBallTab1362 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1362 : ℕ :=
  kernel_nat% (solveBallBlock 42 18 solveBallTab1362)

/-- At the node `18` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1362 :
    solveBallOutputCheck 42 18 solveBallTab1362 solveBallNodeOut1362 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1363 : ℕ := kernel_nat% (solveBallGroup 42 19)

/-- At the node `19` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1363 : solveBallRowsCheck 42 19 solveBallTab1363 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1363 : ℕ :=
  kernel_nat% (solveBallBlock 42 19 solveBallTab1363)

/-- At the node `19` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1363 :
    solveBallOutputCheck 42 19 solveBallTab1363 solveBallNodeOut1363 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1364 : ℕ := kernel_nat% (solveBallGroup 42 20)

/-- At the node `20` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1364 : solveBallRowsCheck 42 20 solveBallTab1364 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1364 : ℕ :=
  kernel_nat% (solveBallBlock 42 20 solveBallTab1364)

/-- At the node `20` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1364 :
    solveBallOutputCheck 42 20 solveBallTab1364 solveBallNodeOut1364 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1365 : ℕ := kernel_nat% (solveBallGroup 42 21)

/-- At the node `21` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1365 : solveBallRowsCheck 42 21 solveBallTab1365 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1365 : ℕ :=
  kernel_nat% (solveBallBlock 42 21 solveBallTab1365)

/-- At the node `21` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1365 :
    solveBallOutputCheck 42 21 solveBallTab1365 solveBallNodeOut1365 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1366 : ℕ := kernel_nat% (solveBallGroup 42 22)

/-- At the node `22` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1366 : solveBallRowsCheck 42 22 solveBallTab1366 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1366 : ℕ :=
  kernel_nat% (solveBallBlock 42 22 solveBallTab1366)

/-- At the node `22` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1366 :
    solveBallOutputCheck 42 22 solveBallTab1366 solveBallNodeOut1366 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1367 : ℕ := kernel_nat% (solveBallGroup 42 23)

/-- At the node `23` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1367 : solveBallRowsCheck 42 23 solveBallTab1367 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1367 : ℕ :=
  kernel_nat% (solveBallBlock 42 23 solveBallTab1367)

/-- At the node `23` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1367 :
    solveBallOutputCheck 42 23 solveBallTab1367 solveBallNodeOut1367 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
