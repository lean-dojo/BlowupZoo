/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes178

/-!
# The nodes 16 to 23 of the panel 47 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `178` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 47 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1520 : ℕ := kernel_nat% (solveBallGroup 47 16)

/-- At the node `16` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1520 : solveBallRowsCheck 47 16 solveBallTab1520 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1520 : ℕ :=
  kernel_nat% (solveBallBlock 47 16 solveBallTab1520)

/-- At the node `16` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1520 :
    solveBallOutputCheck 47 16 solveBallTab1520 solveBallNodeOut1520 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1521 : ℕ := kernel_nat% (solveBallGroup 47 17)

/-- At the node `17` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1521 : solveBallRowsCheck 47 17 solveBallTab1521 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1521 : ℕ :=
  kernel_nat% (solveBallBlock 47 17 solveBallTab1521)

/-- At the node `17` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1521 :
    solveBallOutputCheck 47 17 solveBallTab1521 solveBallNodeOut1521 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1522 : ℕ := kernel_nat% (solveBallGroup 47 18)

/-- At the node `18` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1522 : solveBallRowsCheck 47 18 solveBallTab1522 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1522 : ℕ :=
  kernel_nat% (solveBallBlock 47 18 solveBallTab1522)

/-- At the node `18` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1522 :
    solveBallOutputCheck 47 18 solveBallTab1522 solveBallNodeOut1522 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1523 : ℕ := kernel_nat% (solveBallGroup 47 19)

/-- At the node `19` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1523 : solveBallRowsCheck 47 19 solveBallTab1523 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1523 : ℕ :=
  kernel_nat% (solveBallBlock 47 19 solveBallTab1523)

/-- At the node `19` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1523 :
    solveBallOutputCheck 47 19 solveBallTab1523 solveBallNodeOut1523 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1524 : ℕ := kernel_nat% (solveBallGroup 47 20)

/-- At the node `20` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1524 : solveBallRowsCheck 47 20 solveBallTab1524 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1524 : ℕ :=
  kernel_nat% (solveBallBlock 47 20 solveBallTab1524)

/-- At the node `20` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1524 :
    solveBallOutputCheck 47 20 solveBallTab1524 solveBallNodeOut1524 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1525 : ℕ := kernel_nat% (solveBallGroup 47 21)

/-- At the node `21` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1525 : solveBallRowsCheck 47 21 solveBallTab1525 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1525 : ℕ :=
  kernel_nat% (solveBallBlock 47 21 solveBallTab1525)

/-- At the node `21` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1525 :
    solveBallOutputCheck 47 21 solveBallTab1525 solveBallNodeOut1525 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1526 : ℕ := kernel_nat% (solveBallGroup 47 22)

/-- At the node `22` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1526 : solveBallRowsCheck 47 22 solveBallTab1526 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1526 : ℕ :=
  kernel_nat% (solveBallBlock 47 22 solveBallTab1526)

/-- At the node `22` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1526 :
    solveBallOutputCheck 47 22 solveBallTab1526 solveBallNodeOut1526 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `47`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1527 : ℕ := kernel_nat% (solveBallGroup 47 23)

/-- At the node `23` of the panel `47` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1527 : solveBallRowsCheck 47 23 solveBallTab1527 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `47` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1527 : ℕ :=
  kernel_nat% (solveBallBlock 47 23 solveBallTab1527)

/-- At the node `23` of the panel `47` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1527 :
    solveBallOutputCheck 47 23 solveBallTab1527 solveBallNodeOut1527 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
