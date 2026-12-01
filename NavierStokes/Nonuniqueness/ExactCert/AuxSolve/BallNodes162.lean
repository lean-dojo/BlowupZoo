/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes150

/-!
# The nodes 16 to 23 of the panel 40 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `40`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `150` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 40 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1296 : ℕ := kernel_nat% (solveBallGroup 40 16)

/-- At the node `16` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1296 : solveBallRowsCheck 40 16 solveBallTab1296 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1296 : ℕ :=
  kernel_nat% (solveBallBlock 40 16 solveBallTab1296)

/-- At the node `16` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1296 :
    solveBallOutputCheck 40 16 solveBallTab1296 solveBallNodeOut1296 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1297 : ℕ := kernel_nat% (solveBallGroup 40 17)

/-- At the node `17` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1297 : solveBallRowsCheck 40 17 solveBallTab1297 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1297 : ℕ :=
  kernel_nat% (solveBallBlock 40 17 solveBallTab1297)

/-- At the node `17` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1297 :
    solveBallOutputCheck 40 17 solveBallTab1297 solveBallNodeOut1297 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1298 : ℕ := kernel_nat% (solveBallGroup 40 18)

/-- At the node `18` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1298 : solveBallRowsCheck 40 18 solveBallTab1298 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1298 : ℕ :=
  kernel_nat% (solveBallBlock 40 18 solveBallTab1298)

/-- At the node `18` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1298 :
    solveBallOutputCheck 40 18 solveBallTab1298 solveBallNodeOut1298 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1299 : ℕ := kernel_nat% (solveBallGroup 40 19)

/-- At the node `19` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1299 : solveBallRowsCheck 40 19 solveBallTab1299 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1299 : ℕ :=
  kernel_nat% (solveBallBlock 40 19 solveBallTab1299)

/-- At the node `19` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1299 :
    solveBallOutputCheck 40 19 solveBallTab1299 solveBallNodeOut1299 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1300 : ℕ := kernel_nat% (solveBallGroup 40 20)

/-- At the node `20` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1300 : solveBallRowsCheck 40 20 solveBallTab1300 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1300 : ℕ :=
  kernel_nat% (solveBallBlock 40 20 solveBallTab1300)

/-- At the node `20` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1300 :
    solveBallOutputCheck 40 20 solveBallTab1300 solveBallNodeOut1300 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1301 : ℕ := kernel_nat% (solveBallGroup 40 21)

/-- At the node `21` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1301 : solveBallRowsCheck 40 21 solveBallTab1301 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1301 : ℕ :=
  kernel_nat% (solveBallBlock 40 21 solveBallTab1301)

/-- At the node `21` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1301 :
    solveBallOutputCheck 40 21 solveBallTab1301 solveBallNodeOut1301 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1302 : ℕ := kernel_nat% (solveBallGroup 40 22)

/-- At the node `22` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1302 : solveBallRowsCheck 40 22 solveBallTab1302 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1302 : ℕ :=
  kernel_nat% (solveBallBlock 40 22 solveBallTab1302)

/-- At the node `22` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1302 :
    solveBallOutputCheck 40 22 solveBallTab1302 solveBallNodeOut1302 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1303 : ℕ := kernel_nat% (solveBallGroup 40 23)

/-- At the node `23` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1303 : solveBallRowsCheck 40 23 solveBallTab1303 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1303 : ℕ :=
  kernel_nat% (solveBallBlock 40 23 solveBallTab1303)

/-- At the node `23` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1303 :
    solveBallOutputCheck 40 23 solveBallTab1303 solveBallNodeOut1303 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
