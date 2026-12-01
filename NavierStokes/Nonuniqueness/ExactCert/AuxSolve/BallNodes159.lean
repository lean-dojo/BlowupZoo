/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes147

/-!
# The nodes 24 to 31 of the panel 39 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `39`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `147` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 39 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1272 : ℕ := kernel_nat% (solveBallGroup 39 24)

/-- At the node `24` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1272 : solveBallRowsCheck 39 24 solveBallTab1272 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1272 : ℕ :=
  kernel_nat% (solveBallBlock 39 24 solveBallTab1272)

/-- At the node `24` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1272 :
    solveBallOutputCheck 39 24 solveBallTab1272 solveBallNodeOut1272 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1273 : ℕ := kernel_nat% (solveBallGroup 39 25)

/-- At the node `25` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1273 : solveBallRowsCheck 39 25 solveBallTab1273 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1273 : ℕ :=
  kernel_nat% (solveBallBlock 39 25 solveBallTab1273)

/-- At the node `25` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1273 :
    solveBallOutputCheck 39 25 solveBallTab1273 solveBallNodeOut1273 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1274 : ℕ := kernel_nat% (solveBallGroup 39 26)

/-- At the node `26` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1274 : solveBallRowsCheck 39 26 solveBallTab1274 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1274 : ℕ :=
  kernel_nat% (solveBallBlock 39 26 solveBallTab1274)

/-- At the node `26` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1274 :
    solveBallOutputCheck 39 26 solveBallTab1274 solveBallNodeOut1274 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1275 : ℕ := kernel_nat% (solveBallGroup 39 27)

/-- At the node `27` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1275 : solveBallRowsCheck 39 27 solveBallTab1275 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1275 : ℕ :=
  kernel_nat% (solveBallBlock 39 27 solveBallTab1275)

/-- At the node `27` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1275 :
    solveBallOutputCheck 39 27 solveBallTab1275 solveBallNodeOut1275 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1276 : ℕ := kernel_nat% (solveBallGroup 39 28)

/-- At the node `28` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1276 : solveBallRowsCheck 39 28 solveBallTab1276 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1276 : ℕ :=
  kernel_nat% (solveBallBlock 39 28 solveBallTab1276)

/-- At the node `28` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1276 :
    solveBallOutputCheck 39 28 solveBallTab1276 solveBallNodeOut1276 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1277 : ℕ := kernel_nat% (solveBallGroup 39 29)

/-- At the node `29` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1277 : solveBallRowsCheck 39 29 solveBallTab1277 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1277 : ℕ :=
  kernel_nat% (solveBallBlock 39 29 solveBallTab1277)

/-- At the node `29` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1277 :
    solveBallOutputCheck 39 29 solveBallTab1277 solveBallNodeOut1277 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1278 : ℕ := kernel_nat% (solveBallGroup 39 30)

/-- At the node `30` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1278 : solveBallRowsCheck 39 30 solveBallTab1278 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1278 : ℕ :=
  kernel_nat% (solveBallBlock 39 30 solveBallTab1278)

/-- At the node `30` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1278 :
    solveBallOutputCheck 39 30 solveBallTab1278 solveBallNodeOut1278 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1279 : ℕ := kernel_nat% (solveBallGroup 39 31)

/-- At the node `31` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1279 : solveBallRowsCheck 39 31 solveBallTab1279 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1279 : ℕ :=
  kernel_nat% (solveBallBlock 39 31 solveBallTab1279)

/-- At the node `31` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1279 :
    solveBallOutputCheck 39 31 solveBallTab1279 solveBallNodeOut1279 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
