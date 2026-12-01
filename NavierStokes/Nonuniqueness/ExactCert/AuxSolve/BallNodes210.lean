/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes198

/-!
# The nodes 16 to 23 of the panel 52 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `198` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 52 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1680 : ℕ := kernel_nat% (solveBallGroup 52 16)

/-- At the node `16` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1680 : solveBallRowsCheck 52 16 solveBallTab1680 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1680 : ℕ :=
  kernel_nat% (solveBallBlock 52 16 solveBallTab1680)

/-- At the node `16` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1680 :
    solveBallOutputCheck 52 16 solveBallTab1680 solveBallNodeOut1680 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1681 : ℕ := kernel_nat% (solveBallGroup 52 17)

/-- At the node `17` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1681 : solveBallRowsCheck 52 17 solveBallTab1681 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1681 : ℕ :=
  kernel_nat% (solveBallBlock 52 17 solveBallTab1681)

/-- At the node `17` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1681 :
    solveBallOutputCheck 52 17 solveBallTab1681 solveBallNodeOut1681 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1682 : ℕ := kernel_nat% (solveBallGroup 52 18)

/-- At the node `18` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1682 : solveBallRowsCheck 52 18 solveBallTab1682 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1682 : ℕ :=
  kernel_nat% (solveBallBlock 52 18 solveBallTab1682)

/-- At the node `18` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1682 :
    solveBallOutputCheck 52 18 solveBallTab1682 solveBallNodeOut1682 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1683 : ℕ := kernel_nat% (solveBallGroup 52 19)

/-- At the node `19` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1683 : solveBallRowsCheck 52 19 solveBallTab1683 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1683 : ℕ :=
  kernel_nat% (solveBallBlock 52 19 solveBallTab1683)

/-- At the node `19` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1683 :
    solveBallOutputCheck 52 19 solveBallTab1683 solveBallNodeOut1683 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1684 : ℕ := kernel_nat% (solveBallGroup 52 20)

/-- At the node `20` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1684 : solveBallRowsCheck 52 20 solveBallTab1684 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1684 : ℕ :=
  kernel_nat% (solveBallBlock 52 20 solveBallTab1684)

/-- At the node `20` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1684 :
    solveBallOutputCheck 52 20 solveBallTab1684 solveBallNodeOut1684 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1685 : ℕ := kernel_nat% (solveBallGroup 52 21)

/-- At the node `21` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1685 : solveBallRowsCheck 52 21 solveBallTab1685 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1685 : ℕ :=
  kernel_nat% (solveBallBlock 52 21 solveBallTab1685)

/-- At the node `21` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1685 :
    solveBallOutputCheck 52 21 solveBallTab1685 solveBallNodeOut1685 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1686 : ℕ := kernel_nat% (solveBallGroup 52 22)

/-- At the node `22` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1686 : solveBallRowsCheck 52 22 solveBallTab1686 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1686 : ℕ :=
  kernel_nat% (solveBallBlock 52 22 solveBallTab1686)

/-- At the node `22` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1686 :
    solveBallOutputCheck 52 22 solveBallTab1686 solveBallNodeOut1686 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1687 : ℕ := kernel_nat% (solveBallGroup 52 23)

/-- At the node `23` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1687 : solveBallRowsCheck 52 23 solveBallTab1687 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1687 : ℕ :=
  kernel_nat% (solveBallBlock 52 23 solveBallTab1687)

/-- At the node `23` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1687 :
    solveBallOutputCheck 52 23 solveBallTab1687 solveBallNodeOut1687 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
