/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes182

/-!
# The nodes 16 to 23 of the panel 48 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `48`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `182` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 48 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1552 : ℕ := kernel_nat% (solveBallGroup 48 16)

/-- At the node `16` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1552 : solveBallRowsCheck 48 16 solveBallTab1552 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1552 : ℕ :=
  kernel_nat% (solveBallBlock 48 16 solveBallTab1552)

/-- At the node `16` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1552 :
    solveBallOutputCheck 48 16 solveBallTab1552 solveBallNodeOut1552 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1553 : ℕ := kernel_nat% (solveBallGroup 48 17)

/-- At the node `17` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1553 : solveBallRowsCheck 48 17 solveBallTab1553 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1553 : ℕ :=
  kernel_nat% (solveBallBlock 48 17 solveBallTab1553)

/-- At the node `17` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1553 :
    solveBallOutputCheck 48 17 solveBallTab1553 solveBallNodeOut1553 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1554 : ℕ := kernel_nat% (solveBallGroup 48 18)

/-- At the node `18` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1554 : solveBallRowsCheck 48 18 solveBallTab1554 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1554 : ℕ :=
  kernel_nat% (solveBallBlock 48 18 solveBallTab1554)

/-- At the node `18` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1554 :
    solveBallOutputCheck 48 18 solveBallTab1554 solveBallNodeOut1554 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1555 : ℕ := kernel_nat% (solveBallGroup 48 19)

/-- At the node `19` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1555 : solveBallRowsCheck 48 19 solveBallTab1555 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1555 : ℕ :=
  kernel_nat% (solveBallBlock 48 19 solveBallTab1555)

/-- At the node `19` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1555 :
    solveBallOutputCheck 48 19 solveBallTab1555 solveBallNodeOut1555 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1556 : ℕ := kernel_nat% (solveBallGroup 48 20)

/-- At the node `20` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1556 : solveBallRowsCheck 48 20 solveBallTab1556 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1556 : ℕ :=
  kernel_nat% (solveBallBlock 48 20 solveBallTab1556)

/-- At the node `20` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1556 :
    solveBallOutputCheck 48 20 solveBallTab1556 solveBallNodeOut1556 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1557 : ℕ := kernel_nat% (solveBallGroup 48 21)

/-- At the node `21` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1557 : solveBallRowsCheck 48 21 solveBallTab1557 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1557 : ℕ :=
  kernel_nat% (solveBallBlock 48 21 solveBallTab1557)

/-- At the node `21` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1557 :
    solveBallOutputCheck 48 21 solveBallTab1557 solveBallNodeOut1557 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1558 : ℕ := kernel_nat% (solveBallGroup 48 22)

/-- At the node `22` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1558 : solveBallRowsCheck 48 22 solveBallTab1558 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1558 : ℕ :=
  kernel_nat% (solveBallBlock 48 22 solveBallTab1558)

/-- At the node `22` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1558 :
    solveBallOutputCheck 48 22 solveBallTab1558 solveBallNodeOut1558 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `48`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1559 : ℕ := kernel_nat% (solveBallGroup 48 23)

/-- At the node `23` of the panel `48` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1559 : solveBallRowsCheck 48 23 solveBallTab1559 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `48` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1559 : ℕ :=
  kernel_nat% (solveBallBlock 48 23 solveBallTab1559)

/-- At the node `23` of the panel `48` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1559 :
    solveBallOutputCheck 48 23 solveBallTab1559 solveBallNodeOut1559 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
