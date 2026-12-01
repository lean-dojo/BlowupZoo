/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes201

/-!
# The nodes 8 to 15 of the panel 53 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `201` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 53 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `8` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1704 : ℕ := kernel_nat% (solveBallGroup 53 8)

/-- At the node `8` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1704 : solveBallRowsCheck 53 8 solveBallTab1704 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1704 : ℕ :=
  kernel_nat% (solveBallBlock 53 8 solveBallTab1704)

/-- At the node `8` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1704 :
    solveBallOutputCheck 53 8 solveBallTab1704 solveBallNodeOut1704 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1705 : ℕ := kernel_nat% (solveBallGroup 53 9)

/-- At the node `9` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1705 : solveBallRowsCheck 53 9 solveBallTab1705 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1705 : ℕ :=
  kernel_nat% (solveBallBlock 53 9 solveBallTab1705)

/-- At the node `9` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1705 :
    solveBallOutputCheck 53 9 solveBallTab1705 solveBallNodeOut1705 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1706 : ℕ := kernel_nat% (solveBallGroup 53 10)

/-- At the node `10` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1706 : solveBallRowsCheck 53 10 solveBallTab1706 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1706 : ℕ :=
  kernel_nat% (solveBallBlock 53 10 solveBallTab1706)

/-- At the node `10` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1706 :
    solveBallOutputCheck 53 10 solveBallTab1706 solveBallNodeOut1706 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1707 : ℕ := kernel_nat% (solveBallGroup 53 11)

/-- At the node `11` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1707 : solveBallRowsCheck 53 11 solveBallTab1707 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1707 : ℕ :=
  kernel_nat% (solveBallBlock 53 11 solveBallTab1707)

/-- At the node `11` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1707 :
    solveBallOutputCheck 53 11 solveBallTab1707 solveBallNodeOut1707 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1708 : ℕ := kernel_nat% (solveBallGroup 53 12)

/-- At the node `12` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1708 : solveBallRowsCheck 53 12 solveBallTab1708 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1708 : ℕ :=
  kernel_nat% (solveBallBlock 53 12 solveBallTab1708)

/-- At the node `12` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1708 :
    solveBallOutputCheck 53 12 solveBallTab1708 solveBallNodeOut1708 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1709 : ℕ := kernel_nat% (solveBallGroup 53 13)

/-- At the node `13` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1709 : solveBallRowsCheck 53 13 solveBallTab1709 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1709 : ℕ :=
  kernel_nat% (solveBallBlock 53 13 solveBallTab1709)

/-- At the node `13` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1709 :
    solveBallOutputCheck 53 13 solveBallTab1709 solveBallNodeOut1709 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1710 : ℕ := kernel_nat% (solveBallGroup 53 14)

/-- At the node `14` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1710 : solveBallRowsCheck 53 14 solveBallTab1710 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1710 : ℕ :=
  kernel_nat% (solveBallBlock 53 14 solveBallTab1710)

/-- At the node `14` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1710 :
    solveBallOutputCheck 53 14 solveBallTab1710 solveBallNodeOut1710 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1711 : ℕ := kernel_nat% (solveBallGroup 53 15)

/-- At the node `15` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1711 : solveBallRowsCheck 53 15 solveBallTab1711 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1711 : ℕ :=
  kernel_nat% (solveBallBlock 53 15 solveBallTab1711)

/-- At the node `15` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1711 :
    solveBallOutputCheck 53 15 solveBallTab1711 solveBallNodeOut1711 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
