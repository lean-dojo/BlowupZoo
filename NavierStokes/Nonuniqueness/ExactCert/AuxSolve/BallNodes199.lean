/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes187

/-!
# The nodes 24 to 31 of the panel 49 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `49`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `187` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 49 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1592 : ℕ := kernel_nat% (solveBallGroup 49 24)

/-- At the node `24` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1592 : solveBallRowsCheck 49 24 solveBallTab1592 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1592 : ℕ :=
  kernel_nat% (solveBallBlock 49 24 solveBallTab1592)

/-- At the node `24` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1592 :
    solveBallOutputCheck 49 24 solveBallTab1592 solveBallNodeOut1592 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1593 : ℕ := kernel_nat% (solveBallGroup 49 25)

/-- At the node `25` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1593 : solveBallRowsCheck 49 25 solveBallTab1593 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1593 : ℕ :=
  kernel_nat% (solveBallBlock 49 25 solveBallTab1593)

/-- At the node `25` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1593 :
    solveBallOutputCheck 49 25 solveBallTab1593 solveBallNodeOut1593 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1594 : ℕ := kernel_nat% (solveBallGroup 49 26)

/-- At the node `26` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1594 : solveBallRowsCheck 49 26 solveBallTab1594 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1594 : ℕ :=
  kernel_nat% (solveBallBlock 49 26 solveBallTab1594)

/-- At the node `26` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1594 :
    solveBallOutputCheck 49 26 solveBallTab1594 solveBallNodeOut1594 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1595 : ℕ := kernel_nat% (solveBallGroup 49 27)

/-- At the node `27` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1595 : solveBallRowsCheck 49 27 solveBallTab1595 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1595 : ℕ :=
  kernel_nat% (solveBallBlock 49 27 solveBallTab1595)

/-- At the node `27` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1595 :
    solveBallOutputCheck 49 27 solveBallTab1595 solveBallNodeOut1595 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1596 : ℕ := kernel_nat% (solveBallGroup 49 28)

/-- At the node `28` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1596 : solveBallRowsCheck 49 28 solveBallTab1596 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1596 : ℕ :=
  kernel_nat% (solveBallBlock 49 28 solveBallTab1596)

/-- At the node `28` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1596 :
    solveBallOutputCheck 49 28 solveBallTab1596 solveBallNodeOut1596 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1597 : ℕ := kernel_nat% (solveBallGroup 49 29)

/-- At the node `29` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1597 : solveBallRowsCheck 49 29 solveBallTab1597 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1597 : ℕ :=
  kernel_nat% (solveBallBlock 49 29 solveBallTab1597)

/-- At the node `29` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1597 :
    solveBallOutputCheck 49 29 solveBallTab1597 solveBallNodeOut1597 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1598 : ℕ := kernel_nat% (solveBallGroup 49 30)

/-- At the node `30` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1598 : solveBallRowsCheck 49 30 solveBallTab1598 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1598 : ℕ :=
  kernel_nat% (solveBallBlock 49 30 solveBallTab1598)

/-- At the node `30` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1598 :
    solveBallOutputCheck 49 30 solveBallTab1598 solveBallNodeOut1598 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1599 : ℕ := kernel_nat% (solveBallGroup 49 31)

/-- At the node `31` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1599 : solveBallRowsCheck 49 31 solveBallTab1599 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1599 : ℕ :=
  kernel_nat% (solveBallBlock 49 31 solveBallTab1599)

/-- At the node `31` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1599 :
    solveBallOutputCheck 49 31 solveBallTab1599 solveBallNodeOut1599 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
