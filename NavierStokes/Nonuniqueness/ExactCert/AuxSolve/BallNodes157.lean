/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes145

/-!
# The nodes 8 to 15 of the panel 39 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `145` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 39 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `8` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1256 : ℕ := kernel_nat% (solveBallGroup 39 8)

/-- At the node `8` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1256 : solveBallRowsCheck 39 8 solveBallTab1256 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1256 : ℕ :=
  kernel_nat% (solveBallBlock 39 8 solveBallTab1256)

/-- At the node `8` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1256 :
    solveBallOutputCheck 39 8 solveBallTab1256 solveBallNodeOut1256 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1257 : ℕ := kernel_nat% (solveBallGroup 39 9)

/-- At the node `9` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1257 : solveBallRowsCheck 39 9 solveBallTab1257 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1257 : ℕ :=
  kernel_nat% (solveBallBlock 39 9 solveBallTab1257)

/-- At the node `9` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1257 :
    solveBallOutputCheck 39 9 solveBallTab1257 solveBallNodeOut1257 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1258 : ℕ := kernel_nat% (solveBallGroup 39 10)

/-- At the node `10` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1258 : solveBallRowsCheck 39 10 solveBallTab1258 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1258 : ℕ :=
  kernel_nat% (solveBallBlock 39 10 solveBallTab1258)

/-- At the node `10` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1258 :
    solveBallOutputCheck 39 10 solveBallTab1258 solveBallNodeOut1258 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1259 : ℕ := kernel_nat% (solveBallGroup 39 11)

/-- At the node `11` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1259 : solveBallRowsCheck 39 11 solveBallTab1259 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1259 : ℕ :=
  kernel_nat% (solveBallBlock 39 11 solveBallTab1259)

/-- At the node `11` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1259 :
    solveBallOutputCheck 39 11 solveBallTab1259 solveBallNodeOut1259 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1260 : ℕ := kernel_nat% (solveBallGroup 39 12)

/-- At the node `12` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1260 : solveBallRowsCheck 39 12 solveBallTab1260 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1260 : ℕ :=
  kernel_nat% (solveBallBlock 39 12 solveBallTab1260)

/-- At the node `12` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1260 :
    solveBallOutputCheck 39 12 solveBallTab1260 solveBallNodeOut1260 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1261 : ℕ := kernel_nat% (solveBallGroup 39 13)

/-- At the node `13` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1261 : solveBallRowsCheck 39 13 solveBallTab1261 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1261 : ℕ :=
  kernel_nat% (solveBallBlock 39 13 solveBallTab1261)

/-- At the node `13` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1261 :
    solveBallOutputCheck 39 13 solveBallTab1261 solveBallNodeOut1261 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1262 : ℕ := kernel_nat% (solveBallGroup 39 14)

/-- At the node `14` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1262 : solveBallRowsCheck 39 14 solveBallTab1262 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1262 : ℕ :=
  kernel_nat% (solveBallBlock 39 14 solveBallTab1262)

/-- At the node `14` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1262 :
    solveBallOutputCheck 39 14 solveBallTab1262 solveBallNodeOut1262 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1263 : ℕ := kernel_nat% (solveBallGroup 39 15)

/-- At the node `15` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1263 : solveBallRowsCheck 39 15 solveBallTab1263 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1263 : ℕ :=
  kernel_nat% (solveBallBlock 39 15 solveBallTab1263)

/-- At the node `15` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1263 :
    solveBallOutputCheck 39 15 solveBallTab1263 solveBallNodeOut1263 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
