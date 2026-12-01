/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes124

/-!
# The nodes 0 to 7 of the panel 34 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `34`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `124` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 34 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1088 : ℕ := kernel_nat% (solveBallGroup 34 0)

/-- At the node `0` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1088 : solveBallRowsCheck 34 0 solveBallTab1088 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1088 : ℕ :=
  kernel_nat% (solveBallBlock 34 0 solveBallTab1088)

/-- At the node `0` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1088 :
    solveBallOutputCheck 34 0 solveBallTab1088 solveBallNodeOut1088 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1089 : ℕ := kernel_nat% (solveBallGroup 34 1)

/-- At the node `1` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1089 : solveBallRowsCheck 34 1 solveBallTab1089 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1089 : ℕ :=
  kernel_nat% (solveBallBlock 34 1 solveBallTab1089)

/-- At the node `1` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1089 :
    solveBallOutputCheck 34 1 solveBallTab1089 solveBallNodeOut1089 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1090 : ℕ := kernel_nat% (solveBallGroup 34 2)

/-- At the node `2` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1090 : solveBallRowsCheck 34 2 solveBallTab1090 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1090 : ℕ :=
  kernel_nat% (solveBallBlock 34 2 solveBallTab1090)

/-- At the node `2` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1090 :
    solveBallOutputCheck 34 2 solveBallTab1090 solveBallNodeOut1090 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1091 : ℕ := kernel_nat% (solveBallGroup 34 3)

/-- At the node `3` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1091 : solveBallRowsCheck 34 3 solveBallTab1091 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1091 : ℕ :=
  kernel_nat% (solveBallBlock 34 3 solveBallTab1091)

/-- At the node `3` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1091 :
    solveBallOutputCheck 34 3 solveBallTab1091 solveBallNodeOut1091 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1092 : ℕ := kernel_nat% (solveBallGroup 34 4)

/-- At the node `4` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1092 : solveBallRowsCheck 34 4 solveBallTab1092 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1092 : ℕ :=
  kernel_nat% (solveBallBlock 34 4 solveBallTab1092)

/-- At the node `4` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1092 :
    solveBallOutputCheck 34 4 solveBallTab1092 solveBallNodeOut1092 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1093 : ℕ := kernel_nat% (solveBallGroup 34 5)

/-- At the node `5` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1093 : solveBallRowsCheck 34 5 solveBallTab1093 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1093 : ℕ :=
  kernel_nat% (solveBallBlock 34 5 solveBallTab1093)

/-- At the node `5` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1093 :
    solveBallOutputCheck 34 5 solveBallTab1093 solveBallNodeOut1093 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1094 : ℕ := kernel_nat% (solveBallGroup 34 6)

/-- At the node `6` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1094 : solveBallRowsCheck 34 6 solveBallTab1094 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1094 : ℕ :=
  kernel_nat% (solveBallBlock 34 6 solveBallTab1094)

/-- At the node `6` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1094 :
    solveBallOutputCheck 34 6 solveBallTab1094 solveBallNodeOut1094 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1095 : ℕ := kernel_nat% (solveBallGroup 34 7)

/-- At the node `7` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1095 : solveBallRowsCheck 34 7 solveBallTab1095 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1095 : ℕ :=
  kernel_nat% (solveBallBlock 34 7 solveBallTab1095)

/-- At the node `7` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1095 :
    solveBallOutputCheck 34 7 solveBallTab1095 solveBallNodeOut1095 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
