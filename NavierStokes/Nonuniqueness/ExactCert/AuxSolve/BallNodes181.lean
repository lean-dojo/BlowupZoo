/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes169

/-!
# The nodes 8 to 15 of the panel 45 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `169` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 45 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1448 : ℕ := kernel_nat% (solveBallGroup 45 8)

/-- At the node `8` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1448 : solveBallRowsCheck 45 8 solveBallTab1448 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1448 : ℕ :=
  kernel_nat% (solveBallBlock 45 8 solveBallTab1448)

/-- At the node `8` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1448 :
    solveBallOutputCheck 45 8 solveBallTab1448 solveBallNodeOut1448 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1449 : ℕ := kernel_nat% (solveBallGroup 45 9)

/-- At the node `9` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1449 : solveBallRowsCheck 45 9 solveBallTab1449 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1449 : ℕ :=
  kernel_nat% (solveBallBlock 45 9 solveBallTab1449)

/-- At the node `9` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1449 :
    solveBallOutputCheck 45 9 solveBallTab1449 solveBallNodeOut1449 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1450 : ℕ := kernel_nat% (solveBallGroup 45 10)

/-- At the node `10` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1450 : solveBallRowsCheck 45 10 solveBallTab1450 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1450 : ℕ :=
  kernel_nat% (solveBallBlock 45 10 solveBallTab1450)

/-- At the node `10` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1450 :
    solveBallOutputCheck 45 10 solveBallTab1450 solveBallNodeOut1450 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1451 : ℕ := kernel_nat% (solveBallGroup 45 11)

/-- At the node `11` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1451 : solveBallRowsCheck 45 11 solveBallTab1451 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1451 : ℕ :=
  kernel_nat% (solveBallBlock 45 11 solveBallTab1451)

/-- At the node `11` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1451 :
    solveBallOutputCheck 45 11 solveBallTab1451 solveBallNodeOut1451 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1452 : ℕ := kernel_nat% (solveBallGroup 45 12)

/-- At the node `12` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1452 : solveBallRowsCheck 45 12 solveBallTab1452 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1452 : ℕ :=
  kernel_nat% (solveBallBlock 45 12 solveBallTab1452)

/-- At the node `12` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1452 :
    solveBallOutputCheck 45 12 solveBallTab1452 solveBallNodeOut1452 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1453 : ℕ := kernel_nat% (solveBallGroup 45 13)

/-- At the node `13` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1453 : solveBallRowsCheck 45 13 solveBallTab1453 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1453 : ℕ :=
  kernel_nat% (solveBallBlock 45 13 solveBallTab1453)

/-- At the node `13` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1453 :
    solveBallOutputCheck 45 13 solveBallTab1453 solveBallNodeOut1453 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1454 : ℕ := kernel_nat% (solveBallGroup 45 14)

/-- At the node `14` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1454 : solveBallRowsCheck 45 14 solveBallTab1454 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1454 : ℕ :=
  kernel_nat% (solveBallBlock 45 14 solveBallTab1454)

/-- At the node `14` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1454 :
    solveBallOutputCheck 45 14 solveBallTab1454 solveBallNodeOut1454 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1455 : ℕ := kernel_nat% (solveBallGroup 45 15)

/-- At the node `15` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1455 : solveBallRowsCheck 45 15 solveBallTab1455 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1455 : ℕ :=
  kernel_nat% (solveBallBlock 45 15 solveBallTab1455)

/-- At the node `15` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1455 :
    solveBallOutputCheck 45 15 solveBallTab1455 solveBallNodeOut1455 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
