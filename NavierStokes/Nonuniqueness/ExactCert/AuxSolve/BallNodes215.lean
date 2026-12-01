/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes203

/-!
# The nodes 24 to 31 of the panel 53 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `203` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 53 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1720 : ℕ := kernel_nat% (solveBallGroup 53 24)

/-- At the node `24` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1720 : solveBallRowsCheck 53 24 solveBallTab1720 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1720 : ℕ :=
  kernel_nat% (solveBallBlock 53 24 solveBallTab1720)

/-- At the node `24` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1720 :
    solveBallOutputCheck 53 24 solveBallTab1720 solveBallNodeOut1720 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1721 : ℕ := kernel_nat% (solveBallGroup 53 25)

/-- At the node `25` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1721 : solveBallRowsCheck 53 25 solveBallTab1721 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1721 : ℕ :=
  kernel_nat% (solveBallBlock 53 25 solveBallTab1721)

/-- At the node `25` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1721 :
    solveBallOutputCheck 53 25 solveBallTab1721 solveBallNodeOut1721 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1722 : ℕ := kernel_nat% (solveBallGroup 53 26)

/-- At the node `26` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1722 : solveBallRowsCheck 53 26 solveBallTab1722 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1722 : ℕ :=
  kernel_nat% (solveBallBlock 53 26 solveBallTab1722)

/-- At the node `26` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1722 :
    solveBallOutputCheck 53 26 solveBallTab1722 solveBallNodeOut1722 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1723 : ℕ := kernel_nat% (solveBallGroup 53 27)

/-- At the node `27` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1723 : solveBallRowsCheck 53 27 solveBallTab1723 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1723 : ℕ :=
  kernel_nat% (solveBallBlock 53 27 solveBallTab1723)

/-- At the node `27` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1723 :
    solveBallOutputCheck 53 27 solveBallTab1723 solveBallNodeOut1723 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1724 : ℕ := kernel_nat% (solveBallGroup 53 28)

/-- At the node `28` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1724 : solveBallRowsCheck 53 28 solveBallTab1724 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1724 : ℕ :=
  kernel_nat% (solveBallBlock 53 28 solveBallTab1724)

/-- At the node `28` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1724 :
    solveBallOutputCheck 53 28 solveBallTab1724 solveBallNodeOut1724 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1725 : ℕ := kernel_nat% (solveBallGroup 53 29)

/-- At the node `29` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1725 : solveBallRowsCheck 53 29 solveBallTab1725 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1725 : ℕ :=
  kernel_nat% (solveBallBlock 53 29 solveBallTab1725)

/-- At the node `29` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1725 :
    solveBallOutputCheck 53 29 solveBallTab1725 solveBallNodeOut1725 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1726 : ℕ := kernel_nat% (solveBallGroup 53 30)

/-- At the node `30` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1726 : solveBallRowsCheck 53 30 solveBallTab1726 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1726 : ℕ :=
  kernel_nat% (solveBallBlock 53 30 solveBallTab1726)

/-- At the node `30` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1726 :
    solveBallOutputCheck 53 30 solveBallTab1726 solveBallNodeOut1726 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1727 : ℕ := kernel_nat% (solveBallGroup 53 31)

/-- At the node `31` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1727 : solveBallRowsCheck 53 31 solveBallTab1727 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1727 : ℕ :=
  kernel_nat% (solveBallBlock 53 31 solveBallTab1727)

/-- At the node `31` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1727 :
    solveBallOutputCheck 53 31 solveBallTab1727 solveBallNodeOut1727 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
