/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes149

/-!
# The nodes 8 to 15 of the panel 40 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `149` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 40 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `8` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1288 : ℕ := kernel_nat% (solveBallGroup 40 8)

/-- At the node `8` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1288 : solveBallRowsCheck 40 8 solveBallTab1288 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1288 : ℕ :=
  kernel_nat% (solveBallBlock 40 8 solveBallTab1288)

/-- At the node `8` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1288 :
    solveBallOutputCheck 40 8 solveBallTab1288 solveBallNodeOut1288 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1289 : ℕ := kernel_nat% (solveBallGroup 40 9)

/-- At the node `9` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1289 : solveBallRowsCheck 40 9 solveBallTab1289 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1289 : ℕ :=
  kernel_nat% (solveBallBlock 40 9 solveBallTab1289)

/-- At the node `9` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1289 :
    solveBallOutputCheck 40 9 solveBallTab1289 solveBallNodeOut1289 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1290 : ℕ := kernel_nat% (solveBallGroup 40 10)

/-- At the node `10` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1290 : solveBallRowsCheck 40 10 solveBallTab1290 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1290 : ℕ :=
  kernel_nat% (solveBallBlock 40 10 solveBallTab1290)

/-- At the node `10` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1290 :
    solveBallOutputCheck 40 10 solveBallTab1290 solveBallNodeOut1290 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1291 : ℕ := kernel_nat% (solveBallGroup 40 11)

/-- At the node `11` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1291 : solveBallRowsCheck 40 11 solveBallTab1291 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1291 : ℕ :=
  kernel_nat% (solveBallBlock 40 11 solveBallTab1291)

/-- At the node `11` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1291 :
    solveBallOutputCheck 40 11 solveBallTab1291 solveBallNodeOut1291 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1292 : ℕ := kernel_nat% (solveBallGroup 40 12)

/-- At the node `12` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1292 : solveBallRowsCheck 40 12 solveBallTab1292 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1292 : ℕ :=
  kernel_nat% (solveBallBlock 40 12 solveBallTab1292)

/-- At the node `12` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1292 :
    solveBallOutputCheck 40 12 solveBallTab1292 solveBallNodeOut1292 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1293 : ℕ := kernel_nat% (solveBallGroup 40 13)

/-- At the node `13` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1293 : solveBallRowsCheck 40 13 solveBallTab1293 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1293 : ℕ :=
  kernel_nat% (solveBallBlock 40 13 solveBallTab1293)

/-- At the node `13` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1293 :
    solveBallOutputCheck 40 13 solveBallTab1293 solveBallNodeOut1293 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1294 : ℕ := kernel_nat% (solveBallGroup 40 14)

/-- At the node `14` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1294 : solveBallRowsCheck 40 14 solveBallTab1294 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1294 : ℕ :=
  kernel_nat% (solveBallBlock 40 14 solveBallTab1294)

/-- At the node `14` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1294 :
    solveBallOutputCheck 40 14 solveBallTab1294 solveBallNodeOut1294 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1295 : ℕ := kernel_nat% (solveBallGroup 40 15)

/-- At the node `15` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1295 : solveBallRowsCheck 40 15 solveBallTab1295 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1295 : ℕ :=
  kernel_nat% (solveBallBlock 40 15 solveBallTab1295)

/-- At the node `15` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1295 :
    solveBallOutputCheck 40 15 solveBallTab1295 solveBallNodeOut1295 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
