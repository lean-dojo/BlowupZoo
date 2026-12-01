/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes200

/-!
# The nodes 0 to 7 of the panel 53 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `53`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `200` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 53 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1696 : ℕ := kernel_nat% (solveBallGroup 53 0)

/-- At the node `0` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1696 : solveBallRowsCheck 53 0 solveBallTab1696 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1696 : ℕ :=
  kernel_nat% (solveBallBlock 53 0 solveBallTab1696)

/-- At the node `0` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1696 :
    solveBallOutputCheck 53 0 solveBallTab1696 solveBallNodeOut1696 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1697 : ℕ := kernel_nat% (solveBallGroup 53 1)

/-- At the node `1` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1697 : solveBallRowsCheck 53 1 solveBallTab1697 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1697 : ℕ :=
  kernel_nat% (solveBallBlock 53 1 solveBallTab1697)

/-- At the node `1` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1697 :
    solveBallOutputCheck 53 1 solveBallTab1697 solveBallNodeOut1697 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1698 : ℕ := kernel_nat% (solveBallGroup 53 2)

/-- At the node `2` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1698 : solveBallRowsCheck 53 2 solveBallTab1698 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1698 : ℕ :=
  kernel_nat% (solveBallBlock 53 2 solveBallTab1698)

/-- At the node `2` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1698 :
    solveBallOutputCheck 53 2 solveBallTab1698 solveBallNodeOut1698 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1699 : ℕ := kernel_nat% (solveBallGroup 53 3)

/-- At the node `3` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1699 : solveBallRowsCheck 53 3 solveBallTab1699 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1699 : ℕ :=
  kernel_nat% (solveBallBlock 53 3 solveBallTab1699)

/-- At the node `3` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1699 :
    solveBallOutputCheck 53 3 solveBallTab1699 solveBallNodeOut1699 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1700 : ℕ := kernel_nat% (solveBallGroup 53 4)

/-- At the node `4` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1700 : solveBallRowsCheck 53 4 solveBallTab1700 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1700 : ℕ :=
  kernel_nat% (solveBallBlock 53 4 solveBallTab1700)

/-- At the node `4` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1700 :
    solveBallOutputCheck 53 4 solveBallTab1700 solveBallNodeOut1700 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1701 : ℕ := kernel_nat% (solveBallGroup 53 5)

/-- At the node `5` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1701 : solveBallRowsCheck 53 5 solveBallTab1701 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1701 : ℕ :=
  kernel_nat% (solveBallBlock 53 5 solveBallTab1701)

/-- At the node `5` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1701 :
    solveBallOutputCheck 53 5 solveBallTab1701 solveBallNodeOut1701 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1702 : ℕ := kernel_nat% (solveBallGroup 53 6)

/-- At the node `6` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1702 : solveBallRowsCheck 53 6 solveBallTab1702 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1702 : ℕ :=
  kernel_nat% (solveBallBlock 53 6 solveBallTab1702)

/-- At the node `6` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1702 :
    solveBallOutputCheck 53 6 solveBallTab1702 solveBallNodeOut1702 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1703 : ℕ := kernel_nat% (solveBallGroup 53 7)

/-- At the node `7` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1703 : solveBallRowsCheck 53 7 solveBallTab1703 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1703 : ℕ :=
  kernel_nat% (solveBallBlock 53 7 solveBallTab1703)

/-- At the node `7` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1703 :
    solveBallOutputCheck 53 7 solveBallTab1703 solveBallNodeOut1703 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
