/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes157

/-!
# The nodes 8 to 15 of the panel 42 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `42`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `157` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 42 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1352 : ℕ := kernel_nat% (solveBallGroup 42 8)

/-- At the node `8` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1352 : solveBallRowsCheck 42 8 solveBallTab1352 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1352 : ℕ :=
  kernel_nat% (solveBallBlock 42 8 solveBallTab1352)

/-- At the node `8` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1352 :
    solveBallOutputCheck 42 8 solveBallTab1352 solveBallNodeOut1352 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1353 : ℕ := kernel_nat% (solveBallGroup 42 9)

/-- At the node `9` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1353 : solveBallRowsCheck 42 9 solveBallTab1353 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1353 : ℕ :=
  kernel_nat% (solveBallBlock 42 9 solveBallTab1353)

/-- At the node `9` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1353 :
    solveBallOutputCheck 42 9 solveBallTab1353 solveBallNodeOut1353 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1354 : ℕ := kernel_nat% (solveBallGroup 42 10)

/-- At the node `10` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1354 : solveBallRowsCheck 42 10 solveBallTab1354 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1354 : ℕ :=
  kernel_nat% (solveBallBlock 42 10 solveBallTab1354)

/-- At the node `10` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1354 :
    solveBallOutputCheck 42 10 solveBallTab1354 solveBallNodeOut1354 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1355 : ℕ := kernel_nat% (solveBallGroup 42 11)

/-- At the node `11` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1355 : solveBallRowsCheck 42 11 solveBallTab1355 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1355 : ℕ :=
  kernel_nat% (solveBallBlock 42 11 solveBallTab1355)

/-- At the node `11` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1355 :
    solveBallOutputCheck 42 11 solveBallTab1355 solveBallNodeOut1355 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1356 : ℕ := kernel_nat% (solveBallGroup 42 12)

/-- At the node `12` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1356 : solveBallRowsCheck 42 12 solveBallTab1356 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1356 : ℕ :=
  kernel_nat% (solveBallBlock 42 12 solveBallTab1356)

/-- At the node `12` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1356 :
    solveBallOutputCheck 42 12 solveBallTab1356 solveBallNodeOut1356 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1357 : ℕ := kernel_nat% (solveBallGroup 42 13)

/-- At the node `13` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1357 : solveBallRowsCheck 42 13 solveBallTab1357 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1357 : ℕ :=
  kernel_nat% (solveBallBlock 42 13 solveBallTab1357)

/-- At the node `13` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1357 :
    solveBallOutputCheck 42 13 solveBallTab1357 solveBallNodeOut1357 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1358 : ℕ := kernel_nat% (solveBallGroup 42 14)

/-- At the node `14` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1358 : solveBallRowsCheck 42 14 solveBallTab1358 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1358 : ℕ :=
  kernel_nat% (solveBallBlock 42 14 solveBallTab1358)

/-- At the node `14` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1358 :
    solveBallOutputCheck 42 14 solveBallTab1358 solveBallNodeOut1358 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1359 : ℕ := kernel_nat% (solveBallGroup 42 15)

/-- At the node `15` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1359 : solveBallRowsCheck 42 15 solveBallTab1359 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1359 : ℕ :=
  kernel_nat% (solveBallBlock 42 15 solveBallTab1359)

/-- At the node `15` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1359 :
    solveBallOutputCheck 42 15 solveBallTab1359 solveBallNodeOut1359 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
