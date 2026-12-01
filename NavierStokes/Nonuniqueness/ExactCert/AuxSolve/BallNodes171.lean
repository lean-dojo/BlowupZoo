/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes159

/-!
# The nodes 24 to 31 of the panel 42 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `159` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 42 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1368 : ℕ := kernel_nat% (solveBallGroup 42 24)

/-- At the node `24` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1368 : solveBallRowsCheck 42 24 solveBallTab1368 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1368 : ℕ :=
  kernel_nat% (solveBallBlock 42 24 solveBallTab1368)

/-- At the node `24` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1368 :
    solveBallOutputCheck 42 24 solveBallTab1368 solveBallNodeOut1368 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1369 : ℕ := kernel_nat% (solveBallGroup 42 25)

/-- At the node `25` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1369 : solveBallRowsCheck 42 25 solveBallTab1369 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1369 : ℕ :=
  kernel_nat% (solveBallBlock 42 25 solveBallTab1369)

/-- At the node `25` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1369 :
    solveBallOutputCheck 42 25 solveBallTab1369 solveBallNodeOut1369 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1370 : ℕ := kernel_nat% (solveBallGroup 42 26)

/-- At the node `26` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1370 : solveBallRowsCheck 42 26 solveBallTab1370 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1370 : ℕ :=
  kernel_nat% (solveBallBlock 42 26 solveBallTab1370)

/-- At the node `26` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1370 :
    solveBallOutputCheck 42 26 solveBallTab1370 solveBallNodeOut1370 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1371 : ℕ := kernel_nat% (solveBallGroup 42 27)

/-- At the node `27` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1371 : solveBallRowsCheck 42 27 solveBallTab1371 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1371 : ℕ :=
  kernel_nat% (solveBallBlock 42 27 solveBallTab1371)

/-- At the node `27` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1371 :
    solveBallOutputCheck 42 27 solveBallTab1371 solveBallNodeOut1371 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1372 : ℕ := kernel_nat% (solveBallGroup 42 28)

/-- At the node `28` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1372 : solveBallRowsCheck 42 28 solveBallTab1372 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1372 : ℕ :=
  kernel_nat% (solveBallBlock 42 28 solveBallTab1372)

/-- At the node `28` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1372 :
    solveBallOutputCheck 42 28 solveBallTab1372 solveBallNodeOut1372 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1373 : ℕ := kernel_nat% (solveBallGroup 42 29)

/-- At the node `29` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1373 : solveBallRowsCheck 42 29 solveBallTab1373 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1373 : ℕ :=
  kernel_nat% (solveBallBlock 42 29 solveBallTab1373)

/-- At the node `29` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1373 :
    solveBallOutputCheck 42 29 solveBallTab1373 solveBallNodeOut1373 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1374 : ℕ := kernel_nat% (solveBallGroup 42 30)

/-- At the node `30` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1374 : solveBallRowsCheck 42 30 solveBallTab1374 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1374 : ℕ :=
  kernel_nat% (solveBallBlock 42 30 solveBallTab1374)

/-- At the node `30` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1374 :
    solveBallOutputCheck 42 30 solveBallTab1374 solveBallNodeOut1374 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `42`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1375 : ℕ := kernel_nat% (solveBallGroup 42 31)

/-- At the node `31` of the panel `42` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1375 : solveBallRowsCheck 42 31 solveBallTab1375 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `42` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1375 : ℕ :=
  kernel_nat% (solveBallBlock 42 31 solveBallTab1375)

/-- At the node `31` of the panel `42` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1375 :
    solveBallOutputCheck 42 31 solveBallTab1375 solveBallNodeOut1375 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
