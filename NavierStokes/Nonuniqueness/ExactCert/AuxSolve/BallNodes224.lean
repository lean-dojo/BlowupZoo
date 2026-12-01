/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes212

/-!
# The nodes 0 to 7 of the panel 56 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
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
This module imports the module of the block `212` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 56 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1792 : ℕ := kernel_nat% (solveBallGroup 56 0)

/-- At the node `0` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1792 : solveBallRowsCheck 56 0 solveBallTab1792 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1792 : ℕ :=
  kernel_nat% (solveBallBlock 56 0 solveBallTab1792)

/-- At the node `0` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1792 :
    solveBallOutputCheck 56 0 solveBallTab1792 solveBallNodeOut1792 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1793 : ℕ := kernel_nat% (solveBallGroup 56 1)

/-- At the node `1` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1793 : solveBallRowsCheck 56 1 solveBallTab1793 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1793 : ℕ :=
  kernel_nat% (solveBallBlock 56 1 solveBallTab1793)

/-- At the node `1` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1793 :
    solveBallOutputCheck 56 1 solveBallTab1793 solveBallNodeOut1793 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1794 : ℕ := kernel_nat% (solveBallGroup 56 2)

/-- At the node `2` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1794 : solveBallRowsCheck 56 2 solveBallTab1794 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1794 : ℕ :=
  kernel_nat% (solveBallBlock 56 2 solveBallTab1794)

/-- At the node `2` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1794 :
    solveBallOutputCheck 56 2 solveBallTab1794 solveBallNodeOut1794 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1795 : ℕ := kernel_nat% (solveBallGroup 56 3)

/-- At the node `3` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1795 : solveBallRowsCheck 56 3 solveBallTab1795 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1795 : ℕ :=
  kernel_nat% (solveBallBlock 56 3 solveBallTab1795)

/-- At the node `3` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1795 :
    solveBallOutputCheck 56 3 solveBallTab1795 solveBallNodeOut1795 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1796 : ℕ := kernel_nat% (solveBallGroup 56 4)

/-- At the node `4` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1796 : solveBallRowsCheck 56 4 solveBallTab1796 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1796 : ℕ :=
  kernel_nat% (solveBallBlock 56 4 solveBallTab1796)

/-- At the node `4` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1796 :
    solveBallOutputCheck 56 4 solveBallTab1796 solveBallNodeOut1796 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1797 : ℕ := kernel_nat% (solveBallGroup 56 5)

/-- At the node `5` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1797 : solveBallRowsCheck 56 5 solveBallTab1797 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1797 : ℕ :=
  kernel_nat% (solveBallBlock 56 5 solveBallTab1797)

/-- At the node `5` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1797 :
    solveBallOutputCheck 56 5 solveBallTab1797 solveBallNodeOut1797 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1798 : ℕ := kernel_nat% (solveBallGroup 56 6)

/-- At the node `6` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1798 : solveBallRowsCheck 56 6 solveBallTab1798 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1798 : ℕ :=
  kernel_nat% (solveBallBlock 56 6 solveBallTab1798)

/-- At the node `6` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1798 :
    solveBallOutputCheck 56 6 solveBallTab1798 solveBallNodeOut1798 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1799 : ℕ := kernel_nat% (solveBallGroup 56 7)

/-- At the node `7` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1799 : solveBallRowsCheck 56 7 solveBallTab1799 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1799 : ℕ :=
  kernel_nat% (solveBallBlock 56 7 solveBallTab1799)

/-- At the node `7` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1799 :
    solveBallOutputCheck 56 7 solveBallTab1799 solveBallNodeOut1799 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
