/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes196

/-!
# The nodes 0 to 7 of the panel 52 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `52`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `196` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 52 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1664 : ℕ := kernel_nat% (solveBallGroup 52 0)

/-- At the node `0` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1664 : solveBallRowsCheck 52 0 solveBallTab1664 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1664 : ℕ :=
  kernel_nat% (solveBallBlock 52 0 solveBallTab1664)

/-- At the node `0` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1664 :
    solveBallOutputCheck 52 0 solveBallTab1664 solveBallNodeOut1664 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1665 : ℕ := kernel_nat% (solveBallGroup 52 1)

/-- At the node `1` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1665 : solveBallRowsCheck 52 1 solveBallTab1665 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1665 : ℕ :=
  kernel_nat% (solveBallBlock 52 1 solveBallTab1665)

/-- At the node `1` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1665 :
    solveBallOutputCheck 52 1 solveBallTab1665 solveBallNodeOut1665 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1666 : ℕ := kernel_nat% (solveBallGroup 52 2)

/-- At the node `2` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1666 : solveBallRowsCheck 52 2 solveBallTab1666 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1666 : ℕ :=
  kernel_nat% (solveBallBlock 52 2 solveBallTab1666)

/-- At the node `2` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1666 :
    solveBallOutputCheck 52 2 solveBallTab1666 solveBallNodeOut1666 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1667 : ℕ := kernel_nat% (solveBallGroup 52 3)

/-- At the node `3` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1667 : solveBallRowsCheck 52 3 solveBallTab1667 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1667 : ℕ :=
  kernel_nat% (solveBallBlock 52 3 solveBallTab1667)

/-- At the node `3` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1667 :
    solveBallOutputCheck 52 3 solveBallTab1667 solveBallNodeOut1667 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1668 : ℕ := kernel_nat% (solveBallGroup 52 4)

/-- At the node `4` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1668 : solveBallRowsCheck 52 4 solveBallTab1668 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1668 : ℕ :=
  kernel_nat% (solveBallBlock 52 4 solveBallTab1668)

/-- At the node `4` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1668 :
    solveBallOutputCheck 52 4 solveBallTab1668 solveBallNodeOut1668 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1669 : ℕ := kernel_nat% (solveBallGroup 52 5)

/-- At the node `5` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1669 : solveBallRowsCheck 52 5 solveBallTab1669 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1669 : ℕ :=
  kernel_nat% (solveBallBlock 52 5 solveBallTab1669)

/-- At the node `5` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1669 :
    solveBallOutputCheck 52 5 solveBallTab1669 solveBallNodeOut1669 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1670 : ℕ := kernel_nat% (solveBallGroup 52 6)

/-- At the node `6` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1670 : solveBallRowsCheck 52 6 solveBallTab1670 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1670 : ℕ :=
  kernel_nat% (solveBallBlock 52 6 solveBallTab1670)

/-- At the node `6` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1670 :
    solveBallOutputCheck 52 6 solveBallTab1670 solveBallNodeOut1670 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1671 : ℕ := kernel_nat% (solveBallGroup 52 7)

/-- At the node `7` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1671 : solveBallRowsCheck 52 7 solveBallTab1671 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1671 : ℕ :=
  kernel_nat% (solveBallBlock 52 7 solveBallTab1671)

/-- At the node `7` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1671 :
    solveBallOutputCheck 52 7 solveBallTab1671 solveBallNodeOut1671 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
