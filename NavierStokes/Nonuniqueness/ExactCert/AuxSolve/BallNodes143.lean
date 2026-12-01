/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes131

/-!
# The nodes 24 to 31 of the panel 35 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `35`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `131` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 35 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1144 : ℕ := kernel_nat% (solveBallGroup 35 24)

/-- At the node `24` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1144 : solveBallRowsCheck 35 24 solveBallTab1144 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1144 : ℕ :=
  kernel_nat% (solveBallBlock 35 24 solveBallTab1144)

/-- At the node `24` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1144 :
    solveBallOutputCheck 35 24 solveBallTab1144 solveBallNodeOut1144 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1145 : ℕ := kernel_nat% (solveBallGroup 35 25)

/-- At the node `25` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1145 : solveBallRowsCheck 35 25 solveBallTab1145 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1145 : ℕ :=
  kernel_nat% (solveBallBlock 35 25 solveBallTab1145)

/-- At the node `25` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1145 :
    solveBallOutputCheck 35 25 solveBallTab1145 solveBallNodeOut1145 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1146 : ℕ := kernel_nat% (solveBallGroup 35 26)

/-- At the node `26` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1146 : solveBallRowsCheck 35 26 solveBallTab1146 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1146 : ℕ :=
  kernel_nat% (solveBallBlock 35 26 solveBallTab1146)

/-- At the node `26` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1146 :
    solveBallOutputCheck 35 26 solveBallTab1146 solveBallNodeOut1146 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1147 : ℕ := kernel_nat% (solveBallGroup 35 27)

/-- At the node `27` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1147 : solveBallRowsCheck 35 27 solveBallTab1147 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1147 : ℕ :=
  kernel_nat% (solveBallBlock 35 27 solveBallTab1147)

/-- At the node `27` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1147 :
    solveBallOutputCheck 35 27 solveBallTab1147 solveBallNodeOut1147 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1148 : ℕ := kernel_nat% (solveBallGroup 35 28)

/-- At the node `28` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1148 : solveBallRowsCheck 35 28 solveBallTab1148 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1148 : ℕ :=
  kernel_nat% (solveBallBlock 35 28 solveBallTab1148)

/-- At the node `28` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1148 :
    solveBallOutputCheck 35 28 solveBallTab1148 solveBallNodeOut1148 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1149 : ℕ := kernel_nat% (solveBallGroup 35 29)

/-- At the node `29` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1149 : solveBallRowsCheck 35 29 solveBallTab1149 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1149 : ℕ :=
  kernel_nat% (solveBallBlock 35 29 solveBallTab1149)

/-- At the node `29` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1149 :
    solveBallOutputCheck 35 29 solveBallTab1149 solveBallNodeOut1149 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1150 : ℕ := kernel_nat% (solveBallGroup 35 30)

/-- At the node `30` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1150 : solveBallRowsCheck 35 30 solveBallTab1150 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1150 : ℕ :=
  kernel_nat% (solveBallBlock 35 30 solveBallTab1150)

/-- At the node `30` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1150 :
    solveBallOutputCheck 35 30 solveBallTab1150 solveBallNodeOut1150 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1151 : ℕ := kernel_nat% (solveBallGroup 35 31)

/-- At the node `31` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1151 : solveBallRowsCheck 35 31 solveBallTab1151 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1151 : ℕ :=
  kernel_nat% (solveBallBlock 35 31 solveBallTab1151)

/-- At the node `31` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1151 :
    solveBallOutputCheck 35 31 solveBallTab1151 solveBallNodeOut1151 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
