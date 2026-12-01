/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes0

/-!
# The nodes 0 to 7 of the panel 3 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `3`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `0` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 3 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab96 : ℕ := kernel_nat% (solveBallGroup 3 0)

/-- At the node `0` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node96 : solveBallRowsCheck 3 0 solveBallTab96 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut96 : ℕ :=
  kernel_nat% (solveBallBlock 3 0 solveBallTab96)

/-- At the node `0` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node96 :
    solveBallOutputCheck 3 0 solveBallTab96 solveBallNodeOut96 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab97 : ℕ := kernel_nat% (solveBallGroup 3 1)

/-- At the node `1` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node97 : solveBallRowsCheck 3 1 solveBallTab97 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut97 : ℕ :=
  kernel_nat% (solveBallBlock 3 1 solveBallTab97)

/-- At the node `1` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node97 :
    solveBallOutputCheck 3 1 solveBallTab97 solveBallNodeOut97 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab98 : ℕ := kernel_nat% (solveBallGroup 3 2)

/-- At the node `2` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node98 : solveBallRowsCheck 3 2 solveBallTab98 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut98 : ℕ :=
  kernel_nat% (solveBallBlock 3 2 solveBallTab98)

/-- At the node `2` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node98 :
    solveBallOutputCheck 3 2 solveBallTab98 solveBallNodeOut98 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab99 : ℕ := kernel_nat% (solveBallGroup 3 3)

/-- At the node `3` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node99 : solveBallRowsCheck 3 3 solveBallTab99 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut99 : ℕ :=
  kernel_nat% (solveBallBlock 3 3 solveBallTab99)

/-- At the node `3` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node99 :
    solveBallOutputCheck 3 3 solveBallTab99 solveBallNodeOut99 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab100 : ℕ := kernel_nat% (solveBallGroup 3 4)

/-- At the node `4` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node100 : solveBallRowsCheck 3 4 solveBallTab100 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut100 : ℕ :=
  kernel_nat% (solveBallBlock 3 4 solveBallTab100)

/-- At the node `4` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node100 :
    solveBallOutputCheck 3 4 solveBallTab100 solveBallNodeOut100 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab101 : ℕ := kernel_nat% (solveBallGroup 3 5)

/-- At the node `5` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node101 : solveBallRowsCheck 3 5 solveBallTab101 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut101 : ℕ :=
  kernel_nat% (solveBallBlock 3 5 solveBallTab101)

/-- At the node `5` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node101 :
    solveBallOutputCheck 3 5 solveBallTab101 solveBallNodeOut101 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab102 : ℕ := kernel_nat% (solveBallGroup 3 6)

/-- At the node `6` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node102 : solveBallRowsCheck 3 6 solveBallTab102 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut102 : ℕ :=
  kernel_nat% (solveBallBlock 3 6 solveBallTab102)

/-- At the node `6` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node102 :
    solveBallOutputCheck 3 6 solveBallTab102 solveBallNodeOut102 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `3`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab103 : ℕ := kernel_nat% (solveBallGroup 3 7)

/-- At the node `7` of the panel `3` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node103 : solveBallRowsCheck 3 7 solveBallTab103 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `3` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut103 : ℕ :=
  kernel_nat% (solveBallBlock 3 7 solveBallTab103)

/-- At the node `7` of the panel `3` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node103 :
    solveBallOutputCheck 3 7 solveBallTab103 solveBallNodeOut103 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
