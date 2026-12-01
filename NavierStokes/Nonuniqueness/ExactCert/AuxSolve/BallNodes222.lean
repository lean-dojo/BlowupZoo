/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes210

/-!
# The nodes 16 to 23 of the panel 55 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `55`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `210` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 55 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1776 : ℕ := kernel_nat% (solveBallGroup 55 16)

/-- At the node `16` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1776 : solveBallRowsCheck 55 16 solveBallTab1776 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1776 : ℕ :=
  kernel_nat% (solveBallBlock 55 16 solveBallTab1776)

/-- At the node `16` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1776 :
    solveBallOutputCheck 55 16 solveBallTab1776 solveBallNodeOut1776 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1777 : ℕ := kernel_nat% (solveBallGroup 55 17)

/-- At the node `17` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1777 : solveBallRowsCheck 55 17 solveBallTab1777 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1777 : ℕ :=
  kernel_nat% (solveBallBlock 55 17 solveBallTab1777)

/-- At the node `17` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1777 :
    solveBallOutputCheck 55 17 solveBallTab1777 solveBallNodeOut1777 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1778 : ℕ := kernel_nat% (solveBallGroup 55 18)

/-- At the node `18` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1778 : solveBallRowsCheck 55 18 solveBallTab1778 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1778 : ℕ :=
  kernel_nat% (solveBallBlock 55 18 solveBallTab1778)

/-- At the node `18` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1778 :
    solveBallOutputCheck 55 18 solveBallTab1778 solveBallNodeOut1778 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1779 : ℕ := kernel_nat% (solveBallGroup 55 19)

/-- At the node `19` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1779 : solveBallRowsCheck 55 19 solveBallTab1779 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1779 : ℕ :=
  kernel_nat% (solveBallBlock 55 19 solveBallTab1779)

/-- At the node `19` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1779 :
    solveBallOutputCheck 55 19 solveBallTab1779 solveBallNodeOut1779 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1780 : ℕ := kernel_nat% (solveBallGroup 55 20)

/-- At the node `20` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1780 : solveBallRowsCheck 55 20 solveBallTab1780 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1780 : ℕ :=
  kernel_nat% (solveBallBlock 55 20 solveBallTab1780)

/-- At the node `20` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1780 :
    solveBallOutputCheck 55 20 solveBallTab1780 solveBallNodeOut1780 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1781 : ℕ := kernel_nat% (solveBallGroup 55 21)

/-- At the node `21` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1781 : solveBallRowsCheck 55 21 solveBallTab1781 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1781 : ℕ :=
  kernel_nat% (solveBallBlock 55 21 solveBallTab1781)

/-- At the node `21` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1781 :
    solveBallOutputCheck 55 21 solveBallTab1781 solveBallNodeOut1781 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1782 : ℕ := kernel_nat% (solveBallGroup 55 22)

/-- At the node `22` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1782 : solveBallRowsCheck 55 22 solveBallTab1782 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1782 : ℕ :=
  kernel_nat% (solveBallBlock 55 22 solveBallTab1782)

/-- At the node `22` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1782 :
    solveBallOutputCheck 55 22 solveBallTab1782 solveBallNodeOut1782 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1783 : ℕ := kernel_nat% (solveBallGroup 55 23)

/-- At the node `23` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1783 : solveBallRowsCheck 55 23 solveBallTab1783 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1783 : ℕ :=
  kernel_nat% (solveBallBlock 55 23 solveBallTab1783)

/-- At the node `23` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1783 :
    solveBallOutputCheck 55 23 solveBallTab1783 solveBallNodeOut1783 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
