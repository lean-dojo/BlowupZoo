/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes204

/-!
# The nodes 0 to 7 of the panel 54 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `54`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `204` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 54 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1728 : ℕ := kernel_nat% (solveBallGroup 54 0)

/-- At the node `0` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1728 : solveBallRowsCheck 54 0 solveBallTab1728 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1728 : ℕ :=
  kernel_nat% (solveBallBlock 54 0 solveBallTab1728)

/-- At the node `0` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1728 :
    solveBallOutputCheck 54 0 solveBallTab1728 solveBallNodeOut1728 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1729 : ℕ := kernel_nat% (solveBallGroup 54 1)

/-- At the node `1` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1729 : solveBallRowsCheck 54 1 solveBallTab1729 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1729 : ℕ :=
  kernel_nat% (solveBallBlock 54 1 solveBallTab1729)

/-- At the node `1` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1729 :
    solveBallOutputCheck 54 1 solveBallTab1729 solveBallNodeOut1729 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1730 : ℕ := kernel_nat% (solveBallGroup 54 2)

/-- At the node `2` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1730 : solveBallRowsCheck 54 2 solveBallTab1730 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1730 : ℕ :=
  kernel_nat% (solveBallBlock 54 2 solveBallTab1730)

/-- At the node `2` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1730 :
    solveBallOutputCheck 54 2 solveBallTab1730 solveBallNodeOut1730 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1731 : ℕ := kernel_nat% (solveBallGroup 54 3)

/-- At the node `3` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1731 : solveBallRowsCheck 54 3 solveBallTab1731 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1731 : ℕ :=
  kernel_nat% (solveBallBlock 54 3 solveBallTab1731)

/-- At the node `3` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1731 :
    solveBallOutputCheck 54 3 solveBallTab1731 solveBallNodeOut1731 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1732 : ℕ := kernel_nat% (solveBallGroup 54 4)

/-- At the node `4` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1732 : solveBallRowsCheck 54 4 solveBallTab1732 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1732 : ℕ :=
  kernel_nat% (solveBallBlock 54 4 solveBallTab1732)

/-- At the node `4` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1732 :
    solveBallOutputCheck 54 4 solveBallTab1732 solveBallNodeOut1732 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1733 : ℕ := kernel_nat% (solveBallGroup 54 5)

/-- At the node `5` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1733 : solveBallRowsCheck 54 5 solveBallTab1733 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1733 : ℕ :=
  kernel_nat% (solveBallBlock 54 5 solveBallTab1733)

/-- At the node `5` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1733 :
    solveBallOutputCheck 54 5 solveBallTab1733 solveBallNodeOut1733 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1734 : ℕ := kernel_nat% (solveBallGroup 54 6)

/-- At the node `6` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1734 : solveBallRowsCheck 54 6 solveBallTab1734 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1734 : ℕ :=
  kernel_nat% (solveBallBlock 54 6 solveBallTab1734)

/-- At the node `6` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1734 :
    solveBallOutputCheck 54 6 solveBallTab1734 solveBallNodeOut1734 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1735 : ℕ := kernel_nat% (solveBallGroup 54 7)

/-- At the node `7` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1735 : solveBallRowsCheck 54 7 solveBallTab1735 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1735 : ℕ :=
  kernel_nat% (solveBallBlock 54 7 solveBallTab1735)

/-- At the node `7` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1735 :
    solveBallOutputCheck 54 7 solveBallTab1735 solveBallNodeOut1735 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
