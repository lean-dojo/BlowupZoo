/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes155

/-!
# The nodes 24 to 31 of the panel 41 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `41`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `155` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 41 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1336 : ℕ := kernel_nat% (solveBallGroup 41 24)

/-- At the node `24` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1336 : solveBallRowsCheck 41 24 solveBallTab1336 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1336 : ℕ :=
  kernel_nat% (solveBallBlock 41 24 solveBallTab1336)

/-- At the node `24` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1336 :
    solveBallOutputCheck 41 24 solveBallTab1336 solveBallNodeOut1336 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1337 : ℕ := kernel_nat% (solveBallGroup 41 25)

/-- At the node `25` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1337 : solveBallRowsCheck 41 25 solveBallTab1337 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1337 : ℕ :=
  kernel_nat% (solveBallBlock 41 25 solveBallTab1337)

/-- At the node `25` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1337 :
    solveBallOutputCheck 41 25 solveBallTab1337 solveBallNodeOut1337 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1338 : ℕ := kernel_nat% (solveBallGroup 41 26)

/-- At the node `26` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1338 : solveBallRowsCheck 41 26 solveBallTab1338 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1338 : ℕ :=
  kernel_nat% (solveBallBlock 41 26 solveBallTab1338)

/-- At the node `26` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1338 :
    solveBallOutputCheck 41 26 solveBallTab1338 solveBallNodeOut1338 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1339 : ℕ := kernel_nat% (solveBallGroup 41 27)

/-- At the node `27` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1339 : solveBallRowsCheck 41 27 solveBallTab1339 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1339 : ℕ :=
  kernel_nat% (solveBallBlock 41 27 solveBallTab1339)

/-- At the node `27` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1339 :
    solveBallOutputCheck 41 27 solveBallTab1339 solveBallNodeOut1339 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1340 : ℕ := kernel_nat% (solveBallGroup 41 28)

/-- At the node `28` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1340 : solveBallRowsCheck 41 28 solveBallTab1340 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1340 : ℕ :=
  kernel_nat% (solveBallBlock 41 28 solveBallTab1340)

/-- At the node `28` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1340 :
    solveBallOutputCheck 41 28 solveBallTab1340 solveBallNodeOut1340 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1341 : ℕ := kernel_nat% (solveBallGroup 41 29)

/-- At the node `29` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1341 : solveBallRowsCheck 41 29 solveBallTab1341 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1341 : ℕ :=
  kernel_nat% (solveBallBlock 41 29 solveBallTab1341)

/-- At the node `29` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1341 :
    solveBallOutputCheck 41 29 solveBallTab1341 solveBallNodeOut1341 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1342 : ℕ := kernel_nat% (solveBallGroup 41 30)

/-- At the node `30` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1342 : solveBallRowsCheck 41 30 solveBallTab1342 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1342 : ℕ :=
  kernel_nat% (solveBallBlock 41 30 solveBallTab1342)

/-- At the node `30` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1342 :
    solveBallOutputCheck 41 30 solveBallTab1342 solveBallNodeOut1342 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `41`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1343 : ℕ := kernel_nat% (solveBallGroup 41 31)

/-- At the node `31` of the panel `41` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1343 : solveBallRowsCheck 41 31 solveBallTab1343 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `41` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1343 : ℕ :=
  kernel_nat% (solveBallBlock 41 31 solveBallTab1343)

/-- At the node `31` of the panel `41` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1343 :
    solveBallOutputCheck 41 31 solveBallTab1343 solveBallNodeOut1343 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
