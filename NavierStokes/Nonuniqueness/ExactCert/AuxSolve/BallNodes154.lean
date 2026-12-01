/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes142

/-!
# The nodes 16 to 23 of the panel 38 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `142` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 38 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `16` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1232 : ℕ := kernel_nat% (solveBallGroup 38 16)

/-- At the node `16` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1232 : solveBallRowsCheck 38 16 solveBallTab1232 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1232 : ℕ :=
  kernel_nat% (solveBallBlock 38 16 solveBallTab1232)

/-- At the node `16` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1232 :
    solveBallOutputCheck 38 16 solveBallTab1232 solveBallNodeOut1232 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1233 : ℕ := kernel_nat% (solveBallGroup 38 17)

/-- At the node `17` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1233 : solveBallRowsCheck 38 17 solveBallTab1233 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1233 : ℕ :=
  kernel_nat% (solveBallBlock 38 17 solveBallTab1233)

/-- At the node `17` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1233 :
    solveBallOutputCheck 38 17 solveBallTab1233 solveBallNodeOut1233 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1234 : ℕ := kernel_nat% (solveBallGroup 38 18)

/-- At the node `18` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1234 : solveBallRowsCheck 38 18 solveBallTab1234 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1234 : ℕ :=
  kernel_nat% (solveBallBlock 38 18 solveBallTab1234)

/-- At the node `18` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1234 :
    solveBallOutputCheck 38 18 solveBallTab1234 solveBallNodeOut1234 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1235 : ℕ := kernel_nat% (solveBallGroup 38 19)

/-- At the node `19` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1235 : solveBallRowsCheck 38 19 solveBallTab1235 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1235 : ℕ :=
  kernel_nat% (solveBallBlock 38 19 solveBallTab1235)

/-- At the node `19` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1235 :
    solveBallOutputCheck 38 19 solveBallTab1235 solveBallNodeOut1235 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1236 : ℕ := kernel_nat% (solveBallGroup 38 20)

/-- At the node `20` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1236 : solveBallRowsCheck 38 20 solveBallTab1236 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1236 : ℕ :=
  kernel_nat% (solveBallBlock 38 20 solveBallTab1236)

/-- At the node `20` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1236 :
    solveBallOutputCheck 38 20 solveBallTab1236 solveBallNodeOut1236 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1237 : ℕ := kernel_nat% (solveBallGroup 38 21)

/-- At the node `21` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1237 : solveBallRowsCheck 38 21 solveBallTab1237 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1237 : ℕ :=
  kernel_nat% (solveBallBlock 38 21 solveBallTab1237)

/-- At the node `21` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1237 :
    solveBallOutputCheck 38 21 solveBallTab1237 solveBallNodeOut1237 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1238 : ℕ := kernel_nat% (solveBallGroup 38 22)

/-- At the node `22` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1238 : solveBallRowsCheck 38 22 solveBallTab1238 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1238 : ℕ :=
  kernel_nat% (solveBallBlock 38 22 solveBallTab1238)

/-- At the node `22` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1238 :
    solveBallOutputCheck 38 22 solveBallTab1238 solveBallNodeOut1238 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `38`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1239 : ℕ := kernel_nat% (solveBallGroup 38 23)

/-- At the node `23` of the panel `38` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1239 : solveBallRowsCheck 38 23 solveBallTab1239 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `38` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1239 : ℕ :=
  kernel_nat% (solveBallBlock 38 23 solveBallTab1239)

/-- At the node `23` of the panel `38` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1239 :
    solveBallOutputCheck 38 23 solveBallTab1239 solveBallNodeOut1239 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
