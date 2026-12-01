/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes151

/-!
# The nodes 24 to 31 of the panel 40 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `151` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 40 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1304 : ℕ := kernel_nat% (solveBallGroup 40 24)

/-- At the node `24` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1304 : solveBallRowsCheck 40 24 solveBallTab1304 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1304 : ℕ :=
  kernel_nat% (solveBallBlock 40 24 solveBallTab1304)

/-- At the node `24` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1304 :
    solveBallOutputCheck 40 24 solveBallTab1304 solveBallNodeOut1304 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1305 : ℕ := kernel_nat% (solveBallGroup 40 25)

/-- At the node `25` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1305 : solveBallRowsCheck 40 25 solveBallTab1305 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1305 : ℕ :=
  kernel_nat% (solveBallBlock 40 25 solveBallTab1305)

/-- At the node `25` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1305 :
    solveBallOutputCheck 40 25 solveBallTab1305 solveBallNodeOut1305 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1306 : ℕ := kernel_nat% (solveBallGroup 40 26)

/-- At the node `26` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1306 : solveBallRowsCheck 40 26 solveBallTab1306 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1306 : ℕ :=
  kernel_nat% (solveBallBlock 40 26 solveBallTab1306)

/-- At the node `26` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1306 :
    solveBallOutputCheck 40 26 solveBallTab1306 solveBallNodeOut1306 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1307 : ℕ := kernel_nat% (solveBallGroup 40 27)

/-- At the node `27` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1307 : solveBallRowsCheck 40 27 solveBallTab1307 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1307 : ℕ :=
  kernel_nat% (solveBallBlock 40 27 solveBallTab1307)

/-- At the node `27` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1307 :
    solveBallOutputCheck 40 27 solveBallTab1307 solveBallNodeOut1307 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1308 : ℕ := kernel_nat% (solveBallGroup 40 28)

/-- At the node `28` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1308 : solveBallRowsCheck 40 28 solveBallTab1308 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1308 : ℕ :=
  kernel_nat% (solveBallBlock 40 28 solveBallTab1308)

/-- At the node `28` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1308 :
    solveBallOutputCheck 40 28 solveBallTab1308 solveBallNodeOut1308 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1309 : ℕ := kernel_nat% (solveBallGroup 40 29)

/-- At the node `29` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1309 : solveBallRowsCheck 40 29 solveBallTab1309 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1309 : ℕ :=
  kernel_nat% (solveBallBlock 40 29 solveBallTab1309)

/-- At the node `29` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1309 :
    solveBallOutputCheck 40 29 solveBallTab1309 solveBallNodeOut1309 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1310 : ℕ := kernel_nat% (solveBallGroup 40 30)

/-- At the node `30` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1310 : solveBallRowsCheck 40 30 solveBallTab1310 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1310 : ℕ :=
  kernel_nat% (solveBallBlock 40 30 solveBallTab1310)

/-- At the node `30` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1310 :
    solveBallOutputCheck 40 30 solveBallTab1310 solveBallNodeOut1310 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `40`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1311 : ℕ := kernel_nat% (solveBallGroup 40 31)

/-- At the node `31` of the panel `40` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1311 : solveBallRowsCheck 40 31 solveBallTab1311 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `40` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1311 : ℕ :=
  kernel_nat% (solveBallBlock 40 31 solveBallTab1311)

/-- At the node `31` of the panel `40` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1311 :
    solveBallOutputCheck 40 31 solveBallTab1311 solveBallNodeOut1311 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
