/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes213

/-!
# The nodes 8 to 15 of the panel 56 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `56`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `213` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 56 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1800 : ℕ := kernel_nat% (solveBallGroup 56 8)

/-- At the node `8` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1800 : solveBallRowsCheck 56 8 solveBallTab1800 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1800 : ℕ :=
  kernel_nat% (solveBallBlock 56 8 solveBallTab1800)

/-- At the node `8` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1800 :
    solveBallOutputCheck 56 8 solveBallTab1800 solveBallNodeOut1800 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1801 : ℕ := kernel_nat% (solveBallGroup 56 9)

/-- At the node `9` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1801 : solveBallRowsCheck 56 9 solveBallTab1801 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1801 : ℕ :=
  kernel_nat% (solveBallBlock 56 9 solveBallTab1801)

/-- At the node `9` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1801 :
    solveBallOutputCheck 56 9 solveBallTab1801 solveBallNodeOut1801 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1802 : ℕ := kernel_nat% (solveBallGroup 56 10)

/-- At the node `10` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1802 : solveBallRowsCheck 56 10 solveBallTab1802 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1802 : ℕ :=
  kernel_nat% (solveBallBlock 56 10 solveBallTab1802)

/-- At the node `10` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1802 :
    solveBallOutputCheck 56 10 solveBallTab1802 solveBallNodeOut1802 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1803 : ℕ := kernel_nat% (solveBallGroup 56 11)

/-- At the node `11` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1803 : solveBallRowsCheck 56 11 solveBallTab1803 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1803 : ℕ :=
  kernel_nat% (solveBallBlock 56 11 solveBallTab1803)

/-- At the node `11` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1803 :
    solveBallOutputCheck 56 11 solveBallTab1803 solveBallNodeOut1803 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1804 : ℕ := kernel_nat% (solveBallGroup 56 12)

/-- At the node `12` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1804 : solveBallRowsCheck 56 12 solveBallTab1804 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1804 : ℕ :=
  kernel_nat% (solveBallBlock 56 12 solveBallTab1804)

/-- At the node `12` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1804 :
    solveBallOutputCheck 56 12 solveBallTab1804 solveBallNodeOut1804 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1805 : ℕ := kernel_nat% (solveBallGroup 56 13)

/-- At the node `13` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1805 : solveBallRowsCheck 56 13 solveBallTab1805 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1805 : ℕ :=
  kernel_nat% (solveBallBlock 56 13 solveBallTab1805)

/-- At the node `13` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1805 :
    solveBallOutputCheck 56 13 solveBallTab1805 solveBallNodeOut1805 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1806 : ℕ := kernel_nat% (solveBallGroup 56 14)

/-- At the node `14` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1806 : solveBallRowsCheck 56 14 solveBallTab1806 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1806 : ℕ :=
  kernel_nat% (solveBallBlock 56 14 solveBallTab1806)

/-- At the node `14` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1806 :
    solveBallOutputCheck 56 14 solveBallTab1806 solveBallNodeOut1806 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1807 : ℕ := kernel_nat% (solveBallGroup 56 15)

/-- At the node `15` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1807 : solveBallRowsCheck 56 15 solveBallTab1807 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1807 : ℕ :=
  kernel_nat% (solveBallBlock 56 15 solveBallTab1807)

/-- At the node `15` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1807 :
    solveBallOutputCheck 56 15 solveBallTab1807 solveBallNodeOut1807 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
