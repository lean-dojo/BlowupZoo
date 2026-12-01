/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes195

/-!
# The nodes 24 to 31 of the panel 51 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `195` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 51 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1656 : ℕ := kernel_nat% (solveBallGroup 51 24)

/-- At the node `24` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1656 : solveBallRowsCheck 51 24 solveBallTab1656 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1656 : ℕ :=
  kernel_nat% (solveBallBlock 51 24 solveBallTab1656)

/-- At the node `24` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1656 :
    solveBallOutputCheck 51 24 solveBallTab1656 solveBallNodeOut1656 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1657 : ℕ := kernel_nat% (solveBallGroup 51 25)

/-- At the node `25` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1657 : solveBallRowsCheck 51 25 solveBallTab1657 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1657 : ℕ :=
  kernel_nat% (solveBallBlock 51 25 solveBallTab1657)

/-- At the node `25` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1657 :
    solveBallOutputCheck 51 25 solveBallTab1657 solveBallNodeOut1657 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1658 : ℕ := kernel_nat% (solveBallGroup 51 26)

/-- At the node `26` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1658 : solveBallRowsCheck 51 26 solveBallTab1658 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1658 : ℕ :=
  kernel_nat% (solveBallBlock 51 26 solveBallTab1658)

/-- At the node `26` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1658 :
    solveBallOutputCheck 51 26 solveBallTab1658 solveBallNodeOut1658 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1659 : ℕ := kernel_nat% (solveBallGroup 51 27)

/-- At the node `27` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1659 : solveBallRowsCheck 51 27 solveBallTab1659 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1659 : ℕ :=
  kernel_nat% (solveBallBlock 51 27 solveBallTab1659)

/-- At the node `27` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1659 :
    solveBallOutputCheck 51 27 solveBallTab1659 solveBallNodeOut1659 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1660 : ℕ := kernel_nat% (solveBallGroup 51 28)

/-- At the node `28` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1660 : solveBallRowsCheck 51 28 solveBallTab1660 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1660 : ℕ :=
  kernel_nat% (solveBallBlock 51 28 solveBallTab1660)

/-- At the node `28` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1660 :
    solveBallOutputCheck 51 28 solveBallTab1660 solveBallNodeOut1660 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1661 : ℕ := kernel_nat% (solveBallGroup 51 29)

/-- At the node `29` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1661 : solveBallRowsCheck 51 29 solveBallTab1661 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1661 : ℕ :=
  kernel_nat% (solveBallBlock 51 29 solveBallTab1661)

/-- At the node `29` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1661 :
    solveBallOutputCheck 51 29 solveBallTab1661 solveBallNodeOut1661 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1662 : ℕ := kernel_nat% (solveBallGroup 51 30)

/-- At the node `30` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1662 : solveBallRowsCheck 51 30 solveBallTab1662 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1662 : ℕ :=
  kernel_nat% (solveBallBlock 51 30 solveBallTab1662)

/-- At the node `30` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1662 :
    solveBallOutputCheck 51 30 solveBallTab1662 solveBallNodeOut1662 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1663 : ℕ := kernel_nat% (solveBallGroup 51 31)

/-- At the node `31` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1663 : solveBallRowsCheck 51 31 solveBallTab1663 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1663 : ℕ :=
  kernel_nat% (solveBallBlock 51 31 solveBallTab1663)

/-- At the node `31` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1663 :
    solveBallOutputCheck 51 31 solveBallTab1663 solveBallNodeOut1663 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
