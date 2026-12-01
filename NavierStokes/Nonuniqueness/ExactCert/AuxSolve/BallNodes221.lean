/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes209

/-!
# The nodes 8 to 15 of the panel 55 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `209` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 55 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1768 : ℕ := kernel_nat% (solveBallGroup 55 8)

/-- At the node `8` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1768 : solveBallRowsCheck 55 8 solveBallTab1768 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1768 : ℕ :=
  kernel_nat% (solveBallBlock 55 8 solveBallTab1768)

/-- At the node `8` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1768 :
    solveBallOutputCheck 55 8 solveBallTab1768 solveBallNodeOut1768 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1769 : ℕ := kernel_nat% (solveBallGroup 55 9)

/-- At the node `9` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1769 : solveBallRowsCheck 55 9 solveBallTab1769 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1769 : ℕ :=
  kernel_nat% (solveBallBlock 55 9 solveBallTab1769)

/-- At the node `9` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1769 :
    solveBallOutputCheck 55 9 solveBallTab1769 solveBallNodeOut1769 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1770 : ℕ := kernel_nat% (solveBallGroup 55 10)

/-- At the node `10` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1770 : solveBallRowsCheck 55 10 solveBallTab1770 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1770 : ℕ :=
  kernel_nat% (solveBallBlock 55 10 solveBallTab1770)

/-- At the node `10` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1770 :
    solveBallOutputCheck 55 10 solveBallTab1770 solveBallNodeOut1770 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1771 : ℕ := kernel_nat% (solveBallGroup 55 11)

/-- At the node `11` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1771 : solveBallRowsCheck 55 11 solveBallTab1771 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1771 : ℕ :=
  kernel_nat% (solveBallBlock 55 11 solveBallTab1771)

/-- At the node `11` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1771 :
    solveBallOutputCheck 55 11 solveBallTab1771 solveBallNodeOut1771 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1772 : ℕ := kernel_nat% (solveBallGroup 55 12)

/-- At the node `12` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1772 : solveBallRowsCheck 55 12 solveBallTab1772 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1772 : ℕ :=
  kernel_nat% (solveBallBlock 55 12 solveBallTab1772)

/-- At the node `12` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1772 :
    solveBallOutputCheck 55 12 solveBallTab1772 solveBallNodeOut1772 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1773 : ℕ := kernel_nat% (solveBallGroup 55 13)

/-- At the node `13` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1773 : solveBallRowsCheck 55 13 solveBallTab1773 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1773 : ℕ :=
  kernel_nat% (solveBallBlock 55 13 solveBallTab1773)

/-- At the node `13` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1773 :
    solveBallOutputCheck 55 13 solveBallTab1773 solveBallNodeOut1773 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1774 : ℕ := kernel_nat% (solveBallGroup 55 14)

/-- At the node `14` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1774 : solveBallRowsCheck 55 14 solveBallTab1774 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1774 : ℕ :=
  kernel_nat% (solveBallBlock 55 14 solveBallTab1774)

/-- At the node `14` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1774 :
    solveBallOutputCheck 55 14 solveBallTab1774 solveBallNodeOut1774 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `55`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1775 : ℕ := kernel_nat% (solveBallGroup 55 15)

/-- At the node `15` of the panel `55` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1775 : solveBallRowsCheck 55 15 solveBallTab1775 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `55` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1775 : ℕ :=
  kernel_nat% (solveBallBlock 55 15 solveBallTab1775)

/-- At the node `15` of the panel `55` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1775 :
    solveBallOutputCheck 55 15 solveBallTab1775 solveBallNodeOut1775 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
