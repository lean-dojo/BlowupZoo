/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes167

/-!
# The nodes 24 to 31 of the panel 44 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `167` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 44 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1432 : ℕ := kernel_nat% (solveBallGroup 44 24)

/-- At the node `24` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1432 : solveBallRowsCheck 44 24 solveBallTab1432 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1432 : ℕ :=
  kernel_nat% (solveBallBlock 44 24 solveBallTab1432)

/-- At the node `24` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1432 :
    solveBallOutputCheck 44 24 solveBallTab1432 solveBallNodeOut1432 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1433 : ℕ := kernel_nat% (solveBallGroup 44 25)

/-- At the node `25` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1433 : solveBallRowsCheck 44 25 solveBallTab1433 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1433 : ℕ :=
  kernel_nat% (solveBallBlock 44 25 solveBallTab1433)

/-- At the node `25` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1433 :
    solveBallOutputCheck 44 25 solveBallTab1433 solveBallNodeOut1433 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1434 : ℕ := kernel_nat% (solveBallGroup 44 26)

/-- At the node `26` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1434 : solveBallRowsCheck 44 26 solveBallTab1434 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1434 : ℕ :=
  kernel_nat% (solveBallBlock 44 26 solveBallTab1434)

/-- At the node `26` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1434 :
    solveBallOutputCheck 44 26 solveBallTab1434 solveBallNodeOut1434 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1435 : ℕ := kernel_nat% (solveBallGroup 44 27)

/-- At the node `27` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1435 : solveBallRowsCheck 44 27 solveBallTab1435 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1435 : ℕ :=
  kernel_nat% (solveBallBlock 44 27 solveBallTab1435)

/-- At the node `27` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1435 :
    solveBallOutputCheck 44 27 solveBallTab1435 solveBallNodeOut1435 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1436 : ℕ := kernel_nat% (solveBallGroup 44 28)

/-- At the node `28` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1436 : solveBallRowsCheck 44 28 solveBallTab1436 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1436 : ℕ :=
  kernel_nat% (solveBallBlock 44 28 solveBallTab1436)

/-- At the node `28` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1436 :
    solveBallOutputCheck 44 28 solveBallTab1436 solveBallNodeOut1436 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1437 : ℕ := kernel_nat% (solveBallGroup 44 29)

/-- At the node `29` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1437 : solveBallRowsCheck 44 29 solveBallTab1437 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1437 : ℕ :=
  kernel_nat% (solveBallBlock 44 29 solveBallTab1437)

/-- At the node `29` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1437 :
    solveBallOutputCheck 44 29 solveBallTab1437 solveBallNodeOut1437 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1438 : ℕ := kernel_nat% (solveBallGroup 44 30)

/-- At the node `30` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1438 : solveBallRowsCheck 44 30 solveBallTab1438 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1438 : ℕ :=
  kernel_nat% (solveBallBlock 44 30 solveBallTab1438)

/-- At the node `30` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1438 :
    solveBallOutputCheck 44 30 solveBallTab1438 solveBallNodeOut1438 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `44`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1439 : ℕ := kernel_nat% (solveBallGroup 44 31)

/-- At the node `31` of the panel `44` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1439 : solveBallRowsCheck 44 31 solveBallTab1439 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `44` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1439 : ℕ :=
  kernel_nat% (solveBallBlock 44 31 solveBallTab1439)

/-- At the node `31` of the panel `44` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1439 :
    solveBallOutputCheck 44 31 solveBallTab1439 solveBallNodeOut1439 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
