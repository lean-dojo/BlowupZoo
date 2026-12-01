/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes184

/-!
# The nodes 0 to 7 of the panel 49 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `49`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `184` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 49 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1568 : ℕ := kernel_nat% (solveBallGroup 49 0)

/-- At the node `0` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1568 : solveBallRowsCheck 49 0 solveBallTab1568 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1568 : ℕ :=
  kernel_nat% (solveBallBlock 49 0 solveBallTab1568)

/-- At the node `0` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1568 :
    solveBallOutputCheck 49 0 solveBallTab1568 solveBallNodeOut1568 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1569 : ℕ := kernel_nat% (solveBallGroup 49 1)

/-- At the node `1` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1569 : solveBallRowsCheck 49 1 solveBallTab1569 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1569 : ℕ :=
  kernel_nat% (solveBallBlock 49 1 solveBallTab1569)

/-- At the node `1` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1569 :
    solveBallOutputCheck 49 1 solveBallTab1569 solveBallNodeOut1569 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1570 : ℕ := kernel_nat% (solveBallGroup 49 2)

/-- At the node `2` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1570 : solveBallRowsCheck 49 2 solveBallTab1570 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1570 : ℕ :=
  kernel_nat% (solveBallBlock 49 2 solveBallTab1570)

/-- At the node `2` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1570 :
    solveBallOutputCheck 49 2 solveBallTab1570 solveBallNodeOut1570 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1571 : ℕ := kernel_nat% (solveBallGroup 49 3)

/-- At the node `3` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1571 : solveBallRowsCheck 49 3 solveBallTab1571 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1571 : ℕ :=
  kernel_nat% (solveBallBlock 49 3 solveBallTab1571)

/-- At the node `3` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1571 :
    solveBallOutputCheck 49 3 solveBallTab1571 solveBallNodeOut1571 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1572 : ℕ := kernel_nat% (solveBallGroup 49 4)

/-- At the node `4` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1572 : solveBallRowsCheck 49 4 solveBallTab1572 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1572 : ℕ :=
  kernel_nat% (solveBallBlock 49 4 solveBallTab1572)

/-- At the node `4` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1572 :
    solveBallOutputCheck 49 4 solveBallTab1572 solveBallNodeOut1572 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1573 : ℕ := kernel_nat% (solveBallGroup 49 5)

/-- At the node `5` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1573 : solveBallRowsCheck 49 5 solveBallTab1573 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1573 : ℕ :=
  kernel_nat% (solveBallBlock 49 5 solveBallTab1573)

/-- At the node `5` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1573 :
    solveBallOutputCheck 49 5 solveBallTab1573 solveBallNodeOut1573 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1574 : ℕ := kernel_nat% (solveBallGroup 49 6)

/-- At the node `6` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1574 : solveBallRowsCheck 49 6 solveBallTab1574 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1574 : ℕ :=
  kernel_nat% (solveBallBlock 49 6 solveBallTab1574)

/-- At the node `6` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1574 :
    solveBallOutputCheck 49 6 solveBallTab1574 solveBallNodeOut1574 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `49`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1575 : ℕ := kernel_nat% (solveBallGroup 49 7)

/-- At the node `7` of the panel `49` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1575 : solveBallRowsCheck 49 7 solveBallTab1575 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `49` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1575 : ℕ :=
  kernel_nat% (solveBallBlock 49 7 solveBallTab1575)

/-- At the node `7` of the panel `49` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1575 :
    solveBallOutputCheck 49 7 solveBallTab1575 solveBallNodeOut1575 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
