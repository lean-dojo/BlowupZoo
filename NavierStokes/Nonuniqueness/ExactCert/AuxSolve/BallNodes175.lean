/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes163

/-!
# The nodes 24 to 31 of the panel 43 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `43`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `163` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 43 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1400 : ℕ := kernel_nat% (solveBallGroup 43 24)

/-- At the node `24` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1400 : solveBallRowsCheck 43 24 solveBallTab1400 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1400 : ℕ :=
  kernel_nat% (solveBallBlock 43 24 solveBallTab1400)

/-- At the node `24` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1400 :
    solveBallOutputCheck 43 24 solveBallTab1400 solveBallNodeOut1400 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1401 : ℕ := kernel_nat% (solveBallGroup 43 25)

/-- At the node `25` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1401 : solveBallRowsCheck 43 25 solveBallTab1401 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1401 : ℕ :=
  kernel_nat% (solveBallBlock 43 25 solveBallTab1401)

/-- At the node `25` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1401 :
    solveBallOutputCheck 43 25 solveBallTab1401 solveBallNodeOut1401 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1402 : ℕ := kernel_nat% (solveBallGroup 43 26)

/-- At the node `26` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1402 : solveBallRowsCheck 43 26 solveBallTab1402 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1402 : ℕ :=
  kernel_nat% (solveBallBlock 43 26 solveBallTab1402)

/-- At the node `26` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1402 :
    solveBallOutputCheck 43 26 solveBallTab1402 solveBallNodeOut1402 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1403 : ℕ := kernel_nat% (solveBallGroup 43 27)

/-- At the node `27` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1403 : solveBallRowsCheck 43 27 solveBallTab1403 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1403 : ℕ :=
  kernel_nat% (solveBallBlock 43 27 solveBallTab1403)

/-- At the node `27` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1403 :
    solveBallOutputCheck 43 27 solveBallTab1403 solveBallNodeOut1403 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1404 : ℕ := kernel_nat% (solveBallGroup 43 28)

/-- At the node `28` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1404 : solveBallRowsCheck 43 28 solveBallTab1404 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1404 : ℕ :=
  kernel_nat% (solveBallBlock 43 28 solveBallTab1404)

/-- At the node `28` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1404 :
    solveBallOutputCheck 43 28 solveBallTab1404 solveBallNodeOut1404 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1405 : ℕ := kernel_nat% (solveBallGroup 43 29)

/-- At the node `29` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1405 : solveBallRowsCheck 43 29 solveBallTab1405 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1405 : ℕ :=
  kernel_nat% (solveBallBlock 43 29 solveBallTab1405)

/-- At the node `29` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1405 :
    solveBallOutputCheck 43 29 solveBallTab1405 solveBallNodeOut1405 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1406 : ℕ := kernel_nat% (solveBallGroup 43 30)

/-- At the node `30` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1406 : solveBallRowsCheck 43 30 solveBallTab1406 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1406 : ℕ :=
  kernel_nat% (solveBallBlock 43 30 solveBallTab1406)

/-- At the node `30` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1406 :
    solveBallOutputCheck 43 30 solveBallTab1406 solveBallNodeOut1406 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1407 : ℕ := kernel_nat% (solveBallGroup 43 31)

/-- At the node `31` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1407 : solveBallRowsCheck 43 31 solveBallTab1407 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1407 : ℕ :=
  kernel_nat% (solveBallBlock 43 31 solveBallTab1407)

/-- At the node `31` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1407 :
    solveBallOutputCheck 43 31 solveBallTab1407 solveBallNodeOut1407 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
