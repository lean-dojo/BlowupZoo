/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes199

/-!
# The nodes 24 to 31 of the panel 52 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `199` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 52 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `24` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1688 : ℕ := kernel_nat% (solveBallGroup 52 24)

/-- At the node `24` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1688 : solveBallRowsCheck 52 24 solveBallTab1688 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1688 : ℕ :=
  kernel_nat% (solveBallBlock 52 24 solveBallTab1688)

/-- At the node `24` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1688 :
    solveBallOutputCheck 52 24 solveBallTab1688 solveBallNodeOut1688 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1689 : ℕ := kernel_nat% (solveBallGroup 52 25)

/-- At the node `25` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1689 : solveBallRowsCheck 52 25 solveBallTab1689 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1689 : ℕ :=
  kernel_nat% (solveBallBlock 52 25 solveBallTab1689)

/-- At the node `25` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1689 :
    solveBallOutputCheck 52 25 solveBallTab1689 solveBallNodeOut1689 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1690 : ℕ := kernel_nat% (solveBallGroup 52 26)

/-- At the node `26` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1690 : solveBallRowsCheck 52 26 solveBallTab1690 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1690 : ℕ :=
  kernel_nat% (solveBallBlock 52 26 solveBallTab1690)

/-- At the node `26` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1690 :
    solveBallOutputCheck 52 26 solveBallTab1690 solveBallNodeOut1690 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1691 : ℕ := kernel_nat% (solveBallGroup 52 27)

/-- At the node `27` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1691 : solveBallRowsCheck 52 27 solveBallTab1691 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1691 : ℕ :=
  kernel_nat% (solveBallBlock 52 27 solveBallTab1691)

/-- At the node `27` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1691 :
    solveBallOutputCheck 52 27 solveBallTab1691 solveBallNodeOut1691 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1692 : ℕ := kernel_nat% (solveBallGroup 52 28)

/-- At the node `28` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1692 : solveBallRowsCheck 52 28 solveBallTab1692 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1692 : ℕ :=
  kernel_nat% (solveBallBlock 52 28 solveBallTab1692)

/-- At the node `28` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1692 :
    solveBallOutputCheck 52 28 solveBallTab1692 solveBallNodeOut1692 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1693 : ℕ := kernel_nat% (solveBallGroup 52 29)

/-- At the node `29` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1693 : solveBallRowsCheck 52 29 solveBallTab1693 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1693 : ℕ :=
  kernel_nat% (solveBallBlock 52 29 solveBallTab1693)

/-- At the node `29` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1693 :
    solveBallOutputCheck 52 29 solveBallTab1693 solveBallNodeOut1693 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1694 : ℕ := kernel_nat% (solveBallGroup 52 30)

/-- At the node `30` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1694 : solveBallRowsCheck 52 30 solveBallTab1694 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1694 : ℕ :=
  kernel_nat% (solveBallBlock 52 30 solveBallTab1694)

/-- At the node `30` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1694 :
    solveBallOutputCheck 52 30 solveBallTab1694 solveBallNodeOut1694 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `52`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1695 : ℕ := kernel_nat% (solveBallGroup 52 31)

/-- At the node `31` of the panel `52` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1695 : solveBallRowsCheck 52 31 solveBallTab1695 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `52` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1695 : ℕ :=
  kernel_nat% (solveBallBlock 52 31 solveBallTab1695)

/-- At the node `31` of the panel `52` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1695 :
    solveBallOutputCheck 52 31 solveBallTab1695 solveBallNodeOut1695 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
