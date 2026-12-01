/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes174

/-!
# The nodes 16 to 23 of the panel 46 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `174` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 46 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1488 : ℕ := kernel_nat% (solveBallGroup 46 16)

/-- At the node `16` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1488 : solveBallRowsCheck 46 16 solveBallTab1488 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1488 : ℕ :=
  kernel_nat% (solveBallBlock 46 16 solveBallTab1488)

/-- At the node `16` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1488 :
    solveBallOutputCheck 46 16 solveBallTab1488 solveBallNodeOut1488 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1489 : ℕ := kernel_nat% (solveBallGroup 46 17)

/-- At the node `17` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1489 : solveBallRowsCheck 46 17 solveBallTab1489 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1489 : ℕ :=
  kernel_nat% (solveBallBlock 46 17 solveBallTab1489)

/-- At the node `17` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1489 :
    solveBallOutputCheck 46 17 solveBallTab1489 solveBallNodeOut1489 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1490 : ℕ := kernel_nat% (solveBallGroup 46 18)

/-- At the node `18` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1490 : solveBallRowsCheck 46 18 solveBallTab1490 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1490 : ℕ :=
  kernel_nat% (solveBallBlock 46 18 solveBallTab1490)

/-- At the node `18` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1490 :
    solveBallOutputCheck 46 18 solveBallTab1490 solveBallNodeOut1490 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1491 : ℕ := kernel_nat% (solveBallGroup 46 19)

/-- At the node `19` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1491 : solveBallRowsCheck 46 19 solveBallTab1491 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1491 : ℕ :=
  kernel_nat% (solveBallBlock 46 19 solveBallTab1491)

/-- At the node `19` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1491 :
    solveBallOutputCheck 46 19 solveBallTab1491 solveBallNodeOut1491 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1492 : ℕ := kernel_nat% (solveBallGroup 46 20)

/-- At the node `20` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1492 : solveBallRowsCheck 46 20 solveBallTab1492 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1492 : ℕ :=
  kernel_nat% (solveBallBlock 46 20 solveBallTab1492)

/-- At the node `20` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1492 :
    solveBallOutputCheck 46 20 solveBallTab1492 solveBallNodeOut1492 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1493 : ℕ := kernel_nat% (solveBallGroup 46 21)

/-- At the node `21` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1493 : solveBallRowsCheck 46 21 solveBallTab1493 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1493 : ℕ :=
  kernel_nat% (solveBallBlock 46 21 solveBallTab1493)

/-- At the node `21` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1493 :
    solveBallOutputCheck 46 21 solveBallTab1493 solveBallNodeOut1493 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1494 : ℕ := kernel_nat% (solveBallGroup 46 22)

/-- At the node `22` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1494 : solveBallRowsCheck 46 22 solveBallTab1494 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1494 : ℕ :=
  kernel_nat% (solveBallBlock 46 22 solveBallTab1494)

/-- At the node `22` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1494 :
    solveBallOutputCheck 46 22 solveBallTab1494 solveBallNodeOut1494 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `46`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1495 : ℕ := kernel_nat% (solveBallGroup 46 23)

/-- At the node `23` of the panel `46` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1495 : solveBallRowsCheck 46 23 solveBallTab1495 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `46` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1495 : ℕ :=
  kernel_nat% (solveBallBlock 46 23 solveBallTab1495)

/-- At the node `23` of the panel `46` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1495 :
    solveBallOutputCheck 46 23 solveBallTab1495 solveBallNodeOut1495 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
