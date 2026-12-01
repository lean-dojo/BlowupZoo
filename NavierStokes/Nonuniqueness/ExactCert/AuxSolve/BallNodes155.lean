/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes143

/-!
# The nodes 24 to 31 of the panel 38 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `38`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `143` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 38 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1240 : ℕ := kernel_nat% (solveBallGroup 38 24)

/-- At the node `24` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1240 : solveBallRowsCheck 38 24 solveBallTab1240 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1240 : ℕ :=
  kernel_nat% (solveBallBlock 38 24 solveBallTab1240)

/-- At the node `24` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1240 :
    solveBallOutputCheck 38 24 solveBallTab1240 solveBallNodeOut1240 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1241 : ℕ := kernel_nat% (solveBallGroup 38 25)

/-- At the node `25` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1241 : solveBallRowsCheck 38 25 solveBallTab1241 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1241 : ℕ :=
  kernel_nat% (solveBallBlock 38 25 solveBallTab1241)

/-- At the node `25` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1241 :
    solveBallOutputCheck 38 25 solveBallTab1241 solveBallNodeOut1241 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1242 : ℕ := kernel_nat% (solveBallGroup 38 26)

/-- At the node `26` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1242 : solveBallRowsCheck 38 26 solveBallTab1242 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1242 : ℕ :=
  kernel_nat% (solveBallBlock 38 26 solveBallTab1242)

/-- At the node `26` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1242 :
    solveBallOutputCheck 38 26 solveBallTab1242 solveBallNodeOut1242 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1243 : ℕ := kernel_nat% (solveBallGroup 38 27)

/-- At the node `27` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1243 : solveBallRowsCheck 38 27 solveBallTab1243 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1243 : ℕ :=
  kernel_nat% (solveBallBlock 38 27 solveBallTab1243)

/-- At the node `27` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1243 :
    solveBallOutputCheck 38 27 solveBallTab1243 solveBallNodeOut1243 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1244 : ℕ := kernel_nat% (solveBallGroup 38 28)

/-- At the node `28` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1244 : solveBallRowsCheck 38 28 solveBallTab1244 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1244 : ℕ :=
  kernel_nat% (solveBallBlock 38 28 solveBallTab1244)

/-- At the node `28` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1244 :
    solveBallOutputCheck 38 28 solveBallTab1244 solveBallNodeOut1244 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1245 : ℕ := kernel_nat% (solveBallGroup 38 29)

/-- At the node `29` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1245 : solveBallRowsCheck 38 29 solveBallTab1245 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1245 : ℕ :=
  kernel_nat% (solveBallBlock 38 29 solveBallTab1245)

/-- At the node `29` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1245 :
    solveBallOutputCheck 38 29 solveBallTab1245 solveBallNodeOut1245 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1246 : ℕ := kernel_nat% (solveBallGroup 38 30)

/-- At the node `30` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1246 : solveBallRowsCheck 38 30 solveBallTab1246 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1246 : ℕ :=
  kernel_nat% (solveBallBlock 38 30 solveBallTab1246)

/-- At the node `30` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1246 :
    solveBallOutputCheck 38 30 solveBallTab1246 solveBallNodeOut1246 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1247 : ℕ := kernel_nat% (solveBallGroup 38 31)

/-- At the node `31` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1247 : solveBallRowsCheck 38 31 solveBallTab1247 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1247 : ℕ :=
  kernel_nat% (solveBallBlock 38 31 solveBallTab1247)

/-- At the node `31` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1247 :
    solveBallOutputCheck 38 31 solveBallTab1247 solveBallNodeOut1247 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
