/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes188

/-!
# The nodes 0 to 7 of the panel 50 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `50`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `188` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 50 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1600 : ℕ := kernel_nat% (solveBallGroup 50 0)

/-- At the node `0` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1600 : solveBallRowsCheck 50 0 solveBallTab1600 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1600 : ℕ :=
  kernel_nat% (solveBallBlock 50 0 solveBallTab1600)

/-- At the node `0` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1600 :
    solveBallOutputCheck 50 0 solveBallTab1600 solveBallNodeOut1600 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1601 : ℕ := kernel_nat% (solveBallGroup 50 1)

/-- At the node `1` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1601 : solveBallRowsCheck 50 1 solveBallTab1601 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1601 : ℕ :=
  kernel_nat% (solveBallBlock 50 1 solveBallTab1601)

/-- At the node `1` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1601 :
    solveBallOutputCheck 50 1 solveBallTab1601 solveBallNodeOut1601 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1602 : ℕ := kernel_nat% (solveBallGroup 50 2)

/-- At the node `2` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1602 : solveBallRowsCheck 50 2 solveBallTab1602 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1602 : ℕ :=
  kernel_nat% (solveBallBlock 50 2 solveBallTab1602)

/-- At the node `2` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1602 :
    solveBallOutputCheck 50 2 solveBallTab1602 solveBallNodeOut1602 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1603 : ℕ := kernel_nat% (solveBallGroup 50 3)

/-- At the node `3` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1603 : solveBallRowsCheck 50 3 solveBallTab1603 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1603 : ℕ :=
  kernel_nat% (solveBallBlock 50 3 solveBallTab1603)

/-- At the node `3` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1603 :
    solveBallOutputCheck 50 3 solveBallTab1603 solveBallNodeOut1603 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1604 : ℕ := kernel_nat% (solveBallGroup 50 4)

/-- At the node `4` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1604 : solveBallRowsCheck 50 4 solveBallTab1604 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1604 : ℕ :=
  kernel_nat% (solveBallBlock 50 4 solveBallTab1604)

/-- At the node `4` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1604 :
    solveBallOutputCheck 50 4 solveBallTab1604 solveBallNodeOut1604 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1605 : ℕ := kernel_nat% (solveBallGroup 50 5)

/-- At the node `5` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1605 : solveBallRowsCheck 50 5 solveBallTab1605 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1605 : ℕ :=
  kernel_nat% (solveBallBlock 50 5 solveBallTab1605)

/-- At the node `5` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1605 :
    solveBallOutputCheck 50 5 solveBallTab1605 solveBallNodeOut1605 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1606 : ℕ := kernel_nat% (solveBallGroup 50 6)

/-- At the node `6` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1606 : solveBallRowsCheck 50 6 solveBallTab1606 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1606 : ℕ :=
  kernel_nat% (solveBallBlock 50 6 solveBallTab1606)

/-- At the node `6` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1606 :
    solveBallOutputCheck 50 6 solveBallTab1606 solveBallNodeOut1606 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `50`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1607 : ℕ := kernel_nat% (solveBallGroup 50 7)

/-- At the node `7` of the panel `50` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1607 : solveBallRowsCheck 50 7 solveBallTab1607 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `50` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1607 : ℕ :=
  kernel_nat% (solveBallBlock 50 7 solveBallTab1607)

/-- At the node `7` of the panel `50` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1607 :
    solveBallOutputCheck 50 7 solveBallTab1607 solveBallNodeOut1607 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
