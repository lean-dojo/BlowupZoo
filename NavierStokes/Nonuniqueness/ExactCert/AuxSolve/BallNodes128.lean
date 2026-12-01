/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes116

/-!
# The nodes 0 to 7 of the panel 32 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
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
This module imports the module of the block `116` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 32 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `0` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1024 : ℕ := kernel_nat% (solveBallGroup 32 0)

/-- At the node `0` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1024 : solveBallRowsCheck 32 0 solveBallTab1024 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1024 : ℕ :=
  kernel_nat% (solveBallBlock 32 0 solveBallTab1024)

/-- At the node `0` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1024 :
    solveBallOutputCheck 32 0 solveBallTab1024 solveBallNodeOut1024 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1025 : ℕ := kernel_nat% (solveBallGroup 32 1)

/-- At the node `1` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1025 : solveBallRowsCheck 32 1 solveBallTab1025 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1025 : ℕ :=
  kernel_nat% (solveBallBlock 32 1 solveBallTab1025)

/-- At the node `1` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1025 :
    solveBallOutputCheck 32 1 solveBallTab1025 solveBallNodeOut1025 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1026 : ℕ := kernel_nat% (solveBallGroup 32 2)

/-- At the node `2` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1026 : solveBallRowsCheck 32 2 solveBallTab1026 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1026 : ℕ :=
  kernel_nat% (solveBallBlock 32 2 solveBallTab1026)

/-- At the node `2` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1026 :
    solveBallOutputCheck 32 2 solveBallTab1026 solveBallNodeOut1026 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1027 : ℕ := kernel_nat% (solveBallGroup 32 3)

/-- At the node `3` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1027 : solveBallRowsCheck 32 3 solveBallTab1027 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1027 : ℕ :=
  kernel_nat% (solveBallBlock 32 3 solveBallTab1027)

/-- At the node `3` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1027 :
    solveBallOutputCheck 32 3 solveBallTab1027 solveBallNodeOut1027 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1028 : ℕ := kernel_nat% (solveBallGroup 32 4)

/-- At the node `4` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1028 : solveBallRowsCheck 32 4 solveBallTab1028 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1028 : ℕ :=
  kernel_nat% (solveBallBlock 32 4 solveBallTab1028)

/-- At the node `4` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1028 :
    solveBallOutputCheck 32 4 solveBallTab1028 solveBallNodeOut1028 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1029 : ℕ := kernel_nat% (solveBallGroup 32 5)

/-- At the node `5` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1029 : solveBallRowsCheck 32 5 solveBallTab1029 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1029 : ℕ :=
  kernel_nat% (solveBallBlock 32 5 solveBallTab1029)

/-- At the node `5` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1029 :
    solveBallOutputCheck 32 5 solveBallTab1029 solveBallNodeOut1029 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1030 : ℕ := kernel_nat% (solveBallGroup 32 6)

/-- At the node `6` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1030 : solveBallRowsCheck 32 6 solveBallTab1030 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1030 : ℕ :=
  kernel_nat% (solveBallBlock 32 6 solveBallTab1030)

/-- At the node `6` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1030 :
    solveBallOutputCheck 32 6 solveBallTab1030 solveBallNodeOut1030 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1031 : ℕ := kernel_nat% (solveBallGroup 32 7)

/-- At the node `7` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1031 : solveBallRowsCheck 32 7 solveBallTab1031 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1031 : ℕ :=
  kernel_nat% (solveBallBlock 32 7 solveBallTab1031)

/-- At the node `7` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1031 :
    solveBallOutputCheck 32 7 solveBallTab1031 solveBallNodeOut1031 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
