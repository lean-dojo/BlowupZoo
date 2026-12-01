/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes119

/-!
# The nodes 24 to 31 of the panel 32 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `32`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `119` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 32 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1048 : ℕ := kernel_nat% (solveBallGroup 32 24)

/-- At the node `24` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1048 : solveBallRowsCheck 32 24 solveBallTab1048 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1048 : ℕ :=
  kernel_nat% (solveBallBlock 32 24 solveBallTab1048)

/-- At the node `24` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1048 :
    solveBallOutputCheck 32 24 solveBallTab1048 solveBallNodeOut1048 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1049 : ℕ := kernel_nat% (solveBallGroup 32 25)

/-- At the node `25` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1049 : solveBallRowsCheck 32 25 solveBallTab1049 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1049 : ℕ :=
  kernel_nat% (solveBallBlock 32 25 solveBallTab1049)

/-- At the node `25` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1049 :
    solveBallOutputCheck 32 25 solveBallTab1049 solveBallNodeOut1049 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1050 : ℕ := kernel_nat% (solveBallGroup 32 26)

/-- At the node `26` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1050 : solveBallRowsCheck 32 26 solveBallTab1050 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1050 : ℕ :=
  kernel_nat% (solveBallBlock 32 26 solveBallTab1050)

/-- At the node `26` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1050 :
    solveBallOutputCheck 32 26 solveBallTab1050 solveBallNodeOut1050 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1051 : ℕ := kernel_nat% (solveBallGroup 32 27)

/-- At the node `27` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1051 : solveBallRowsCheck 32 27 solveBallTab1051 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1051 : ℕ :=
  kernel_nat% (solveBallBlock 32 27 solveBallTab1051)

/-- At the node `27` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1051 :
    solveBallOutputCheck 32 27 solveBallTab1051 solveBallNodeOut1051 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1052 : ℕ := kernel_nat% (solveBallGroup 32 28)

/-- At the node `28` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1052 : solveBallRowsCheck 32 28 solveBallTab1052 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1052 : ℕ :=
  kernel_nat% (solveBallBlock 32 28 solveBallTab1052)

/-- At the node `28` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1052 :
    solveBallOutputCheck 32 28 solveBallTab1052 solveBallNodeOut1052 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1053 : ℕ := kernel_nat% (solveBallGroup 32 29)

/-- At the node `29` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1053 : solveBallRowsCheck 32 29 solveBallTab1053 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1053 : ℕ :=
  kernel_nat% (solveBallBlock 32 29 solveBallTab1053)

/-- At the node `29` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1053 :
    solveBallOutputCheck 32 29 solveBallTab1053 solveBallNodeOut1053 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1054 : ℕ := kernel_nat% (solveBallGroup 32 30)

/-- At the node `30` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1054 : solveBallRowsCheck 32 30 solveBallTab1054 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1054 : ℕ :=
  kernel_nat% (solveBallBlock 32 30 solveBallTab1054)

/-- At the node `30` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1054 :
    solveBallOutputCheck 32 30 solveBallTab1054 solveBallNodeOut1054 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1055 : ℕ := kernel_nat% (solveBallGroup 32 31)

/-- At the node `31` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1055 : solveBallRowsCheck 32 31 solveBallTab1055 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1055 : ℕ :=
  kernel_nat% (solveBallBlock 32 31 solveBallTab1055)

/-- At the node `31` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1055 :
    solveBallOutputCheck 32 31 solveBallTab1055 solveBallNodeOut1055 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
