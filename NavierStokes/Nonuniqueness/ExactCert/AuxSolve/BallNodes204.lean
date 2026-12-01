/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes192

/-!
# The nodes 0 to 7 of the panel 51 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `51`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `192` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 51 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1632 : ℕ := kernel_nat% (solveBallGroup 51 0)

/-- At the node `0` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1632 : solveBallRowsCheck 51 0 solveBallTab1632 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1632 : ℕ :=
  kernel_nat% (solveBallBlock 51 0 solveBallTab1632)

/-- At the node `0` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1632 :
    solveBallOutputCheck 51 0 solveBallTab1632 solveBallNodeOut1632 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1633 : ℕ := kernel_nat% (solveBallGroup 51 1)

/-- At the node `1` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1633 : solveBallRowsCheck 51 1 solveBallTab1633 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1633 : ℕ :=
  kernel_nat% (solveBallBlock 51 1 solveBallTab1633)

/-- At the node `1` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1633 :
    solveBallOutputCheck 51 1 solveBallTab1633 solveBallNodeOut1633 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1634 : ℕ := kernel_nat% (solveBallGroup 51 2)

/-- At the node `2` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1634 : solveBallRowsCheck 51 2 solveBallTab1634 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1634 : ℕ :=
  kernel_nat% (solveBallBlock 51 2 solveBallTab1634)

/-- At the node `2` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1634 :
    solveBallOutputCheck 51 2 solveBallTab1634 solveBallNodeOut1634 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1635 : ℕ := kernel_nat% (solveBallGroup 51 3)

/-- At the node `3` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1635 : solveBallRowsCheck 51 3 solveBallTab1635 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1635 : ℕ :=
  kernel_nat% (solveBallBlock 51 3 solveBallTab1635)

/-- At the node `3` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1635 :
    solveBallOutputCheck 51 3 solveBallTab1635 solveBallNodeOut1635 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1636 : ℕ := kernel_nat% (solveBallGroup 51 4)

/-- At the node `4` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1636 : solveBallRowsCheck 51 4 solveBallTab1636 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1636 : ℕ :=
  kernel_nat% (solveBallBlock 51 4 solveBallTab1636)

/-- At the node `4` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1636 :
    solveBallOutputCheck 51 4 solveBallTab1636 solveBallNodeOut1636 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1637 : ℕ := kernel_nat% (solveBallGroup 51 5)

/-- At the node `5` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1637 : solveBallRowsCheck 51 5 solveBallTab1637 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1637 : ℕ :=
  kernel_nat% (solveBallBlock 51 5 solveBallTab1637)

/-- At the node `5` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1637 :
    solveBallOutputCheck 51 5 solveBallTab1637 solveBallNodeOut1637 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1638 : ℕ := kernel_nat% (solveBallGroup 51 6)

/-- At the node `6` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1638 : solveBallRowsCheck 51 6 solveBallTab1638 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1638 : ℕ :=
  kernel_nat% (solveBallBlock 51 6 solveBallTab1638)

/-- At the node `6` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1638 :
    solveBallOutputCheck 51 6 solveBallTab1638 solveBallNodeOut1638 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1639 : ℕ := kernel_nat% (solveBallGroup 51 7)

/-- At the node `7` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1639 : solveBallRowsCheck 51 7 solveBallTab1639 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1639 : ℕ :=
  kernel_nat% (solveBallBlock 51 7 solveBallTab1639)

/-- At the node `7` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1639 :
    solveBallOutputCheck 51 7 solveBallTab1639 solveBallNodeOut1639 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
