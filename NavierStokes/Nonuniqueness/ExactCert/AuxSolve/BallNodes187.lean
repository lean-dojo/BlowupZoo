/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes175

/-!
# The nodes 24 to 31 of the panel 46 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `46`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `175` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 46 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1496 : ℕ := kernel_nat% (solveBallGroup 46 24)

/-- At the node `24` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1496 : solveBallRowsCheck 46 24 solveBallTab1496 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1496 : ℕ :=
  kernel_nat% (solveBallBlock 46 24 solveBallTab1496)

/-- At the node `24` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1496 :
    solveBallOutputCheck 46 24 solveBallTab1496 solveBallNodeOut1496 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1497 : ℕ := kernel_nat% (solveBallGroup 46 25)

/-- At the node `25` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1497 : solveBallRowsCheck 46 25 solveBallTab1497 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1497 : ℕ :=
  kernel_nat% (solveBallBlock 46 25 solveBallTab1497)

/-- At the node `25` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1497 :
    solveBallOutputCheck 46 25 solveBallTab1497 solveBallNodeOut1497 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1498 : ℕ := kernel_nat% (solveBallGroup 46 26)

/-- At the node `26` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1498 : solveBallRowsCheck 46 26 solveBallTab1498 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1498 : ℕ :=
  kernel_nat% (solveBallBlock 46 26 solveBallTab1498)

/-- At the node `26` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1498 :
    solveBallOutputCheck 46 26 solveBallTab1498 solveBallNodeOut1498 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1499 : ℕ := kernel_nat% (solveBallGroup 46 27)

/-- At the node `27` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1499 : solveBallRowsCheck 46 27 solveBallTab1499 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1499 : ℕ :=
  kernel_nat% (solveBallBlock 46 27 solveBallTab1499)

/-- At the node `27` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1499 :
    solveBallOutputCheck 46 27 solveBallTab1499 solveBallNodeOut1499 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1500 : ℕ := kernel_nat% (solveBallGroup 46 28)

/-- At the node `28` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1500 : solveBallRowsCheck 46 28 solveBallTab1500 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1500 : ℕ :=
  kernel_nat% (solveBallBlock 46 28 solveBallTab1500)

/-- At the node `28` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1500 :
    solveBallOutputCheck 46 28 solveBallTab1500 solveBallNodeOut1500 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1501 : ℕ := kernel_nat% (solveBallGroup 46 29)

/-- At the node `29` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1501 : solveBallRowsCheck 46 29 solveBallTab1501 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1501 : ℕ :=
  kernel_nat% (solveBallBlock 46 29 solveBallTab1501)

/-- At the node `29` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1501 :
    solveBallOutputCheck 46 29 solveBallTab1501 solveBallNodeOut1501 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1502 : ℕ := kernel_nat% (solveBallGroup 46 30)

/-- At the node `30` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1502 : solveBallRowsCheck 46 30 solveBallTab1502 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1502 : ℕ :=
  kernel_nat% (solveBallBlock 46 30 solveBallTab1502)

/-- At the node `30` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1502 :
    solveBallOutputCheck 46 30 solveBallTab1502 solveBallNodeOut1502 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1503 : ℕ := kernel_nat% (solveBallGroup 46 31)

/-- At the node `31` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1503 : solveBallRowsCheck 46 31 solveBallTab1503 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1503 : ℕ :=
  kernel_nat% (solveBallBlock 46 31 solveBallTab1503)

/-- At the node `31` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1503 :
    solveBallOutputCheck 46 31 solveBallTab1503 solveBallNodeOut1503 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
