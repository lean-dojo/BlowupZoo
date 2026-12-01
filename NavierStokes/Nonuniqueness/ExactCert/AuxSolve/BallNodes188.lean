/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes176

/-!
# The nodes 0 to 7 of the panel 47 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `47`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `176` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 47 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1504 : ℕ := kernel_nat% (solveBallGroup 47 0)

/-- At the node `0` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1504 : solveBallRowsCheck 47 0 solveBallTab1504 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1504 : ℕ :=
  kernel_nat% (solveBallBlock 47 0 solveBallTab1504)

/-- At the node `0` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1504 :
    solveBallOutputCheck 47 0 solveBallTab1504 solveBallNodeOut1504 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1505 : ℕ := kernel_nat% (solveBallGroup 47 1)

/-- At the node `1` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1505 : solveBallRowsCheck 47 1 solveBallTab1505 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1505 : ℕ :=
  kernel_nat% (solveBallBlock 47 1 solveBallTab1505)

/-- At the node `1` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1505 :
    solveBallOutputCheck 47 1 solveBallTab1505 solveBallNodeOut1505 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1506 : ℕ := kernel_nat% (solveBallGroup 47 2)

/-- At the node `2` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1506 : solveBallRowsCheck 47 2 solveBallTab1506 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1506 : ℕ :=
  kernel_nat% (solveBallBlock 47 2 solveBallTab1506)

/-- At the node `2` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1506 :
    solveBallOutputCheck 47 2 solveBallTab1506 solveBallNodeOut1506 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1507 : ℕ := kernel_nat% (solveBallGroup 47 3)

/-- At the node `3` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1507 : solveBallRowsCheck 47 3 solveBallTab1507 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1507 : ℕ :=
  kernel_nat% (solveBallBlock 47 3 solveBallTab1507)

/-- At the node `3` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1507 :
    solveBallOutputCheck 47 3 solveBallTab1507 solveBallNodeOut1507 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1508 : ℕ := kernel_nat% (solveBallGroup 47 4)

/-- At the node `4` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1508 : solveBallRowsCheck 47 4 solveBallTab1508 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1508 : ℕ :=
  kernel_nat% (solveBallBlock 47 4 solveBallTab1508)

/-- At the node `4` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1508 :
    solveBallOutputCheck 47 4 solveBallTab1508 solveBallNodeOut1508 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1509 : ℕ := kernel_nat% (solveBallGroup 47 5)

/-- At the node `5` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1509 : solveBallRowsCheck 47 5 solveBallTab1509 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1509 : ℕ :=
  kernel_nat% (solveBallBlock 47 5 solveBallTab1509)

/-- At the node `5` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1509 :
    solveBallOutputCheck 47 5 solveBallTab1509 solveBallNodeOut1509 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1510 : ℕ := kernel_nat% (solveBallGroup 47 6)

/-- At the node `6` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1510 : solveBallRowsCheck 47 6 solveBallTab1510 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1510 : ℕ :=
  kernel_nat% (solveBallBlock 47 6 solveBallTab1510)

/-- At the node `6` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1510 :
    solveBallOutputCheck 47 6 solveBallTab1510 solveBallNodeOut1510 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1511 : ℕ := kernel_nat% (solveBallGroup 47 7)

/-- At the node `7` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1511 : solveBallRowsCheck 47 7 solveBallTab1511 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1511 : ℕ :=
  kernel_nat% (solveBallBlock 47 7 solveBallTab1511)

/-- At the node `7` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1511 :
    solveBallOutputCheck 47 7 solveBallTab1511 solveBallNodeOut1511 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
