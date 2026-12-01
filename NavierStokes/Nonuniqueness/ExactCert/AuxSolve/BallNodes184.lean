/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes172

/-!
# The nodes 0 to 7 of the panel 46 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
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
This module imports the module of the block `172` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 46 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1472 : ℕ := kernel_nat% (solveBallGroup 46 0)

/-- At the node `0` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1472 : solveBallRowsCheck 46 0 solveBallTab1472 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1472 : ℕ :=
  kernel_nat% (solveBallBlock 46 0 solveBallTab1472)

/-- At the node `0` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1472 :
    solveBallOutputCheck 46 0 solveBallTab1472 solveBallNodeOut1472 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1473 : ℕ := kernel_nat% (solveBallGroup 46 1)

/-- At the node `1` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1473 : solveBallRowsCheck 46 1 solveBallTab1473 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1473 : ℕ :=
  kernel_nat% (solveBallBlock 46 1 solveBallTab1473)

/-- At the node `1` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1473 :
    solveBallOutputCheck 46 1 solveBallTab1473 solveBallNodeOut1473 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1474 : ℕ := kernel_nat% (solveBallGroup 46 2)

/-- At the node `2` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1474 : solveBallRowsCheck 46 2 solveBallTab1474 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1474 : ℕ :=
  kernel_nat% (solveBallBlock 46 2 solveBallTab1474)

/-- At the node `2` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1474 :
    solveBallOutputCheck 46 2 solveBallTab1474 solveBallNodeOut1474 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1475 : ℕ := kernel_nat% (solveBallGroup 46 3)

/-- At the node `3` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1475 : solveBallRowsCheck 46 3 solveBallTab1475 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1475 : ℕ :=
  kernel_nat% (solveBallBlock 46 3 solveBallTab1475)

/-- At the node `3` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1475 :
    solveBallOutputCheck 46 3 solveBallTab1475 solveBallNodeOut1475 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1476 : ℕ := kernel_nat% (solveBallGroup 46 4)

/-- At the node `4` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1476 : solveBallRowsCheck 46 4 solveBallTab1476 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1476 : ℕ :=
  kernel_nat% (solveBallBlock 46 4 solveBallTab1476)

/-- At the node `4` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1476 :
    solveBallOutputCheck 46 4 solveBallTab1476 solveBallNodeOut1476 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1477 : ℕ := kernel_nat% (solveBallGroup 46 5)

/-- At the node `5` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1477 : solveBallRowsCheck 46 5 solveBallTab1477 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1477 : ℕ :=
  kernel_nat% (solveBallBlock 46 5 solveBallTab1477)

/-- At the node `5` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1477 :
    solveBallOutputCheck 46 5 solveBallTab1477 solveBallNodeOut1477 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1478 : ℕ := kernel_nat% (solveBallGroup 46 6)

/-- At the node `6` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1478 : solveBallRowsCheck 46 6 solveBallTab1478 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1478 : ℕ :=
  kernel_nat% (solveBallBlock 46 6 solveBallTab1478)

/-- At the node `6` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1478 :
    solveBallOutputCheck 46 6 solveBallTab1478 solveBallNodeOut1478 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1479 : ℕ := kernel_nat% (solveBallGroup 46 7)

/-- At the node `7` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1479 : solveBallRowsCheck 46 7 solveBallTab1479 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1479 : ℕ :=
  kernel_nat% (solveBallBlock 46 7 solveBallTab1479)

/-- At the node `7` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1479 :
    solveBallOutputCheck 46 7 solveBallTab1479 solveBallNodeOut1479 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
