/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes162

/-!
# The nodes 16 to 23 of the panel 43 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `43`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `162` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 43 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1392 : ℕ := kernel_nat% (solveBallGroup 43 16)

/-- At the node `16` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1392 : solveBallRowsCheck 43 16 solveBallTab1392 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1392 : ℕ :=
  kernel_nat% (solveBallBlock 43 16 solveBallTab1392)

/-- At the node `16` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1392 :
    solveBallOutputCheck 43 16 solveBallTab1392 solveBallNodeOut1392 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1393 : ℕ := kernel_nat% (solveBallGroup 43 17)

/-- At the node `17` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1393 : solveBallRowsCheck 43 17 solveBallTab1393 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1393 : ℕ :=
  kernel_nat% (solveBallBlock 43 17 solveBallTab1393)

/-- At the node `17` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1393 :
    solveBallOutputCheck 43 17 solveBallTab1393 solveBallNodeOut1393 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1394 : ℕ := kernel_nat% (solveBallGroup 43 18)

/-- At the node `18` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1394 : solveBallRowsCheck 43 18 solveBallTab1394 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1394 : ℕ :=
  kernel_nat% (solveBallBlock 43 18 solveBallTab1394)

/-- At the node `18` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1394 :
    solveBallOutputCheck 43 18 solveBallTab1394 solveBallNodeOut1394 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1395 : ℕ := kernel_nat% (solveBallGroup 43 19)

/-- At the node `19` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1395 : solveBallRowsCheck 43 19 solveBallTab1395 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1395 : ℕ :=
  kernel_nat% (solveBallBlock 43 19 solveBallTab1395)

/-- At the node `19` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1395 :
    solveBallOutputCheck 43 19 solveBallTab1395 solveBallNodeOut1395 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1396 : ℕ := kernel_nat% (solveBallGroup 43 20)

/-- At the node `20` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1396 : solveBallRowsCheck 43 20 solveBallTab1396 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1396 : ℕ :=
  kernel_nat% (solveBallBlock 43 20 solveBallTab1396)

/-- At the node `20` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1396 :
    solveBallOutputCheck 43 20 solveBallTab1396 solveBallNodeOut1396 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1397 : ℕ := kernel_nat% (solveBallGroup 43 21)

/-- At the node `21` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1397 : solveBallRowsCheck 43 21 solveBallTab1397 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1397 : ℕ :=
  kernel_nat% (solveBallBlock 43 21 solveBallTab1397)

/-- At the node `21` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1397 :
    solveBallOutputCheck 43 21 solveBallTab1397 solveBallNodeOut1397 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1398 : ℕ := kernel_nat% (solveBallGroup 43 22)

/-- At the node `22` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1398 : solveBallRowsCheck 43 22 solveBallTab1398 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1398 : ℕ :=
  kernel_nat% (solveBallBlock 43 22 solveBallTab1398)

/-- At the node `22` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1398 :
    solveBallOutputCheck 43 22 solveBallTab1398 solveBallNodeOut1398 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `43`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1399 : ℕ := kernel_nat% (solveBallGroup 43 23)

/-- At the node `23` of the panel `43` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1399 : solveBallRowsCheck 43 23 solveBallTab1399 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `43` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1399 : ℕ :=
  kernel_nat% (solveBallBlock 43 23 solveBallTab1399)

/-- At the node `23` of the panel `43` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1399 :
    solveBallOutputCheck 43 23 solveBallTab1399 solveBallNodeOut1399 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
