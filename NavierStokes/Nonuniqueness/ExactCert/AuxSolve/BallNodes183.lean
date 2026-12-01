/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes171

/-!
# The nodes 24 to 31 of the panel 45 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `45`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `171` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 45 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `24` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1464 : ℕ := kernel_nat% (solveBallGroup 45 24)

/-- At the node `24` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1464 : solveBallRowsCheck 45 24 solveBallTab1464 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1464 : ℕ :=
  kernel_nat% (solveBallBlock 45 24 solveBallTab1464)

/-- At the node `24` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1464 :
    solveBallOutputCheck 45 24 solveBallTab1464 solveBallNodeOut1464 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1465 : ℕ := kernel_nat% (solveBallGroup 45 25)

/-- At the node `25` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1465 : solveBallRowsCheck 45 25 solveBallTab1465 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1465 : ℕ :=
  kernel_nat% (solveBallBlock 45 25 solveBallTab1465)

/-- At the node `25` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1465 :
    solveBallOutputCheck 45 25 solveBallTab1465 solveBallNodeOut1465 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1466 : ℕ := kernel_nat% (solveBallGroup 45 26)

/-- At the node `26` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1466 : solveBallRowsCheck 45 26 solveBallTab1466 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1466 : ℕ :=
  kernel_nat% (solveBallBlock 45 26 solveBallTab1466)

/-- At the node `26` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1466 :
    solveBallOutputCheck 45 26 solveBallTab1466 solveBallNodeOut1466 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1467 : ℕ := kernel_nat% (solveBallGroup 45 27)

/-- At the node `27` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1467 : solveBallRowsCheck 45 27 solveBallTab1467 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1467 : ℕ :=
  kernel_nat% (solveBallBlock 45 27 solveBallTab1467)

/-- At the node `27` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1467 :
    solveBallOutputCheck 45 27 solveBallTab1467 solveBallNodeOut1467 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1468 : ℕ := kernel_nat% (solveBallGroup 45 28)

/-- At the node `28` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1468 : solveBallRowsCheck 45 28 solveBallTab1468 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1468 : ℕ :=
  kernel_nat% (solveBallBlock 45 28 solveBallTab1468)

/-- At the node `28` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1468 :
    solveBallOutputCheck 45 28 solveBallTab1468 solveBallNodeOut1468 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1469 : ℕ := kernel_nat% (solveBallGroup 45 29)

/-- At the node `29` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1469 : solveBallRowsCheck 45 29 solveBallTab1469 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1469 : ℕ :=
  kernel_nat% (solveBallBlock 45 29 solveBallTab1469)

/-- At the node `29` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1469 :
    solveBallOutputCheck 45 29 solveBallTab1469 solveBallNodeOut1469 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1470 : ℕ := kernel_nat% (solveBallGroup 45 30)

/-- At the node `30` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1470 : solveBallRowsCheck 45 30 solveBallTab1470 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1470 : ℕ :=
  kernel_nat% (solveBallBlock 45 30 solveBallTab1470)

/-- At the node `30` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1470 :
    solveBallOutputCheck 45 30 solveBallTab1470 solveBallNodeOut1470 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1471 : ℕ := kernel_nat% (solveBallGroup 45 31)

/-- At the node `31` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1471 : solveBallRowsCheck 45 31 solveBallTab1471 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1471 : ℕ :=
  kernel_nat% (solveBallBlock 45 31 solveBallTab1471)

/-- At the node `31` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1471 :
    solveBallOutputCheck 45 31 solveBallTab1471 solveBallNodeOut1471 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
