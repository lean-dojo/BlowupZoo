/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes170

/-!
# The nodes 16 to 23 of the panel 45 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `45`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `170` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 45 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1456 : ℕ := kernel_nat% (solveBallGroup 45 16)

/-- At the node `16` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1456 : solveBallRowsCheck 45 16 solveBallTab1456 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1456 : ℕ :=
  kernel_nat% (solveBallBlock 45 16 solveBallTab1456)

/-- At the node `16` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1456 :
    solveBallOutputCheck 45 16 solveBallTab1456 solveBallNodeOut1456 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1457 : ℕ := kernel_nat% (solveBallGroup 45 17)

/-- At the node `17` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1457 : solveBallRowsCheck 45 17 solveBallTab1457 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1457 : ℕ :=
  kernel_nat% (solveBallBlock 45 17 solveBallTab1457)

/-- At the node `17` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1457 :
    solveBallOutputCheck 45 17 solveBallTab1457 solveBallNodeOut1457 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1458 : ℕ := kernel_nat% (solveBallGroup 45 18)

/-- At the node `18` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1458 : solveBallRowsCheck 45 18 solveBallTab1458 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1458 : ℕ :=
  kernel_nat% (solveBallBlock 45 18 solveBallTab1458)

/-- At the node `18` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1458 :
    solveBallOutputCheck 45 18 solveBallTab1458 solveBallNodeOut1458 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1459 : ℕ := kernel_nat% (solveBallGroup 45 19)

/-- At the node `19` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1459 : solveBallRowsCheck 45 19 solveBallTab1459 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1459 : ℕ :=
  kernel_nat% (solveBallBlock 45 19 solveBallTab1459)

/-- At the node `19` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1459 :
    solveBallOutputCheck 45 19 solveBallTab1459 solveBallNodeOut1459 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1460 : ℕ := kernel_nat% (solveBallGroup 45 20)

/-- At the node `20` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1460 : solveBallRowsCheck 45 20 solveBallTab1460 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1460 : ℕ :=
  kernel_nat% (solveBallBlock 45 20 solveBallTab1460)

/-- At the node `20` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1460 :
    solveBallOutputCheck 45 20 solveBallTab1460 solveBallNodeOut1460 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1461 : ℕ := kernel_nat% (solveBallGroup 45 21)

/-- At the node `21` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1461 : solveBallRowsCheck 45 21 solveBallTab1461 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1461 : ℕ :=
  kernel_nat% (solveBallBlock 45 21 solveBallTab1461)

/-- At the node `21` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1461 :
    solveBallOutputCheck 45 21 solveBallTab1461 solveBallNodeOut1461 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1462 : ℕ := kernel_nat% (solveBallGroup 45 22)

/-- At the node `22` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1462 : solveBallRowsCheck 45 22 solveBallTab1462 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1462 : ℕ :=
  kernel_nat% (solveBallBlock 45 22 solveBallTab1462)

/-- At the node `22` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1462 :
    solveBallOutputCheck 45 22 solveBallTab1462 solveBallNodeOut1462 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `45`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1463 : ℕ := kernel_nat% (solveBallGroup 45 23)

/-- At the node `23` of the panel `45` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1463 : solveBallRowsCheck 45 23 solveBallTab1463 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `45` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1463 : ℕ :=
  kernel_nat% (solveBallBlock 45 23 solveBallTab1463)

/-- At the node `23` of the panel `45` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1463 :
    solveBallOutputCheck 45 23 solveBallTab1463 solveBallNodeOut1463 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
