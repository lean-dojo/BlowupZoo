/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes144

/-!
# The nodes 0 to 7 of the panel 39 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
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
This module imports the module of the block `144` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 39 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1248 : ℕ := kernel_nat% (solveBallGroup 39 0)

/-- At the node `0` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1248 : solveBallRowsCheck 39 0 solveBallTab1248 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1248 : ℕ :=
  kernel_nat% (solveBallBlock 39 0 solveBallTab1248)

/-- At the node `0` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1248 :
    solveBallOutputCheck 39 0 solveBallTab1248 solveBallNodeOut1248 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1249 : ℕ := kernel_nat% (solveBallGroup 39 1)

/-- At the node `1` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1249 : solveBallRowsCheck 39 1 solveBallTab1249 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1249 : ℕ :=
  kernel_nat% (solveBallBlock 39 1 solveBallTab1249)

/-- At the node `1` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1249 :
    solveBallOutputCheck 39 1 solveBallTab1249 solveBallNodeOut1249 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1250 : ℕ := kernel_nat% (solveBallGroup 39 2)

/-- At the node `2` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1250 : solveBallRowsCheck 39 2 solveBallTab1250 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1250 : ℕ :=
  kernel_nat% (solveBallBlock 39 2 solveBallTab1250)

/-- At the node `2` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1250 :
    solveBallOutputCheck 39 2 solveBallTab1250 solveBallNodeOut1250 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1251 : ℕ := kernel_nat% (solveBallGroup 39 3)

/-- At the node `3` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1251 : solveBallRowsCheck 39 3 solveBallTab1251 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1251 : ℕ :=
  kernel_nat% (solveBallBlock 39 3 solveBallTab1251)

/-- At the node `3` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1251 :
    solveBallOutputCheck 39 3 solveBallTab1251 solveBallNodeOut1251 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1252 : ℕ := kernel_nat% (solveBallGroup 39 4)

/-- At the node `4` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1252 : solveBallRowsCheck 39 4 solveBallTab1252 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1252 : ℕ :=
  kernel_nat% (solveBallBlock 39 4 solveBallTab1252)

/-- At the node `4` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1252 :
    solveBallOutputCheck 39 4 solveBallTab1252 solveBallNodeOut1252 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1253 : ℕ := kernel_nat% (solveBallGroup 39 5)

/-- At the node `5` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1253 : solveBallRowsCheck 39 5 solveBallTab1253 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1253 : ℕ :=
  kernel_nat% (solveBallBlock 39 5 solveBallTab1253)

/-- At the node `5` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1253 :
    solveBallOutputCheck 39 5 solveBallTab1253 solveBallNodeOut1253 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1254 : ℕ := kernel_nat% (solveBallGroup 39 6)

/-- At the node `6` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1254 : solveBallRowsCheck 39 6 solveBallTab1254 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1254 : ℕ :=
  kernel_nat% (solveBallBlock 39 6 solveBallTab1254)

/-- At the node `6` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1254 :
    solveBallOutputCheck 39 6 solveBallTab1254 solveBallNodeOut1254 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `39`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1255 : ℕ := kernel_nat% (solveBallGroup 39 7)

/-- At the node `7` of the panel `39` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1255 : solveBallRowsCheck 39 7 solveBallTab1255 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `39` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1255 : ℕ :=
  kernel_nat% (solveBallBlock 39 7 solveBallTab1255)

/-- At the node `7` of the panel `39` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1255 :
    solveBallOutputCheck 39 7 solveBallTab1255 solveBallNodeOut1255 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
