/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes193

/-!
# The nodes 8 to 15 of the panel 51 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `193` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 51 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1640 : ℕ := kernel_nat% (solveBallGroup 51 8)

/-- At the node `8` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1640 : solveBallRowsCheck 51 8 solveBallTab1640 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1640 : ℕ :=
  kernel_nat% (solveBallBlock 51 8 solveBallTab1640)

/-- At the node `8` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1640 :
    solveBallOutputCheck 51 8 solveBallTab1640 solveBallNodeOut1640 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1641 : ℕ := kernel_nat% (solveBallGroup 51 9)

/-- At the node `9` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1641 : solveBallRowsCheck 51 9 solveBallTab1641 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1641 : ℕ :=
  kernel_nat% (solveBallBlock 51 9 solveBallTab1641)

/-- At the node `9` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1641 :
    solveBallOutputCheck 51 9 solveBallTab1641 solveBallNodeOut1641 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1642 : ℕ := kernel_nat% (solveBallGroup 51 10)

/-- At the node `10` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1642 : solveBallRowsCheck 51 10 solveBallTab1642 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1642 : ℕ :=
  kernel_nat% (solveBallBlock 51 10 solveBallTab1642)

/-- At the node `10` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1642 :
    solveBallOutputCheck 51 10 solveBallTab1642 solveBallNodeOut1642 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1643 : ℕ := kernel_nat% (solveBallGroup 51 11)

/-- At the node `11` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1643 : solveBallRowsCheck 51 11 solveBallTab1643 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1643 : ℕ :=
  kernel_nat% (solveBallBlock 51 11 solveBallTab1643)

/-- At the node `11` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1643 :
    solveBallOutputCheck 51 11 solveBallTab1643 solveBallNodeOut1643 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1644 : ℕ := kernel_nat% (solveBallGroup 51 12)

/-- At the node `12` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1644 : solveBallRowsCheck 51 12 solveBallTab1644 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1644 : ℕ :=
  kernel_nat% (solveBallBlock 51 12 solveBallTab1644)

/-- At the node `12` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1644 :
    solveBallOutputCheck 51 12 solveBallTab1644 solveBallNodeOut1644 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1645 : ℕ := kernel_nat% (solveBallGroup 51 13)

/-- At the node `13` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1645 : solveBallRowsCheck 51 13 solveBallTab1645 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1645 : ℕ :=
  kernel_nat% (solveBallBlock 51 13 solveBallTab1645)

/-- At the node `13` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1645 :
    solveBallOutputCheck 51 13 solveBallTab1645 solveBallNodeOut1645 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1646 : ℕ := kernel_nat% (solveBallGroup 51 14)

/-- At the node `14` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1646 : solveBallRowsCheck 51 14 solveBallTab1646 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1646 : ℕ :=
  kernel_nat% (solveBallBlock 51 14 solveBallTab1646)

/-- At the node `14` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1646 :
    solveBallOutputCheck 51 14 solveBallTab1646 solveBallNodeOut1646 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `51`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1647 : ℕ := kernel_nat% (solveBallGroup 51 15)

/-- At the node `15` of the panel `51` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1647 : solveBallRowsCheck 51 15 solveBallTab1647 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `51` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1647 : ℕ :=
  kernel_nat% (solveBallBlock 51 15 solveBallTab1647)

/-- At the node `15` of the panel `51` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1647 :
    solveBallOutputCheck 51 15 solveBallTab1647 solveBallNodeOut1647 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
