/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes127

/-!
# The nodes 24 to 31 of the panel 34 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `127` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 34 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1112 : ℕ := kernel_nat% (solveBallGroup 34 24)

/-- At the node `24` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1112 : solveBallRowsCheck 34 24 solveBallTab1112 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1112 : ℕ :=
  kernel_nat% (solveBallBlock 34 24 solveBallTab1112)

/-- At the node `24` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1112 :
    solveBallOutputCheck 34 24 solveBallTab1112 solveBallNodeOut1112 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1113 : ℕ := kernel_nat% (solveBallGroup 34 25)

/-- At the node `25` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1113 : solveBallRowsCheck 34 25 solveBallTab1113 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1113 : ℕ :=
  kernel_nat% (solveBallBlock 34 25 solveBallTab1113)

/-- At the node `25` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1113 :
    solveBallOutputCheck 34 25 solveBallTab1113 solveBallNodeOut1113 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1114 : ℕ := kernel_nat% (solveBallGroup 34 26)

/-- At the node `26` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1114 : solveBallRowsCheck 34 26 solveBallTab1114 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1114 : ℕ :=
  kernel_nat% (solveBallBlock 34 26 solveBallTab1114)

/-- At the node `26` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1114 :
    solveBallOutputCheck 34 26 solveBallTab1114 solveBallNodeOut1114 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1115 : ℕ := kernel_nat% (solveBallGroup 34 27)

/-- At the node `27` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1115 : solveBallRowsCheck 34 27 solveBallTab1115 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1115 : ℕ :=
  kernel_nat% (solveBallBlock 34 27 solveBallTab1115)

/-- At the node `27` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1115 :
    solveBallOutputCheck 34 27 solveBallTab1115 solveBallNodeOut1115 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1116 : ℕ := kernel_nat% (solveBallGroup 34 28)

/-- At the node `28` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1116 : solveBallRowsCheck 34 28 solveBallTab1116 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1116 : ℕ :=
  kernel_nat% (solveBallBlock 34 28 solveBallTab1116)

/-- At the node `28` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1116 :
    solveBallOutputCheck 34 28 solveBallTab1116 solveBallNodeOut1116 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1117 : ℕ := kernel_nat% (solveBallGroup 34 29)

/-- At the node `29` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1117 : solveBallRowsCheck 34 29 solveBallTab1117 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1117 : ℕ :=
  kernel_nat% (solveBallBlock 34 29 solveBallTab1117)

/-- At the node `29` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1117 :
    solveBallOutputCheck 34 29 solveBallTab1117 solveBallNodeOut1117 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1118 : ℕ := kernel_nat% (solveBallGroup 34 30)

/-- At the node `30` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1118 : solveBallRowsCheck 34 30 solveBallTab1118 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1118 : ℕ :=
  kernel_nat% (solveBallBlock 34 30 solveBallTab1118)

/-- At the node `30` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1118 :
    solveBallOutputCheck 34 30 solveBallTab1118 solveBallNodeOut1118 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `34`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1119 : ℕ := kernel_nat% (solveBallGroup 34 31)

/-- At the node `31` of the panel `34` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1119 : solveBallRowsCheck 34 31 solveBallTab1119 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `34` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1119 : ℕ :=
  kernel_nat% (solveBallBlock 34 31 solveBallTab1119)

/-- At the node `31` of the panel `34` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1119 :
    solveBallOutputCheck 34 31 solveBallTab1119 solveBallNodeOut1119 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
