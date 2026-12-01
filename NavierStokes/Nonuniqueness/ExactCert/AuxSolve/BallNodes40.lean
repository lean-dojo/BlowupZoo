/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes28

/-!
# The nodes 0 to 7 of the panel 10 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `10`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `28` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 10 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab320 : ℕ := kernel_nat% (solveBallGroup 10 0)

/-- At the node `0` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node320 : solveBallRowsCheck 10 0 solveBallTab320 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut320 : ℕ :=
  kernel_nat% (solveBallBlock 10 0 solveBallTab320)

/-- At the node `0` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node320 :
    solveBallOutputCheck 10 0 solveBallTab320 solveBallNodeOut320 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab321 : ℕ := kernel_nat% (solveBallGroup 10 1)

/-- At the node `1` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node321 : solveBallRowsCheck 10 1 solveBallTab321 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut321 : ℕ :=
  kernel_nat% (solveBallBlock 10 1 solveBallTab321)

/-- At the node `1` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node321 :
    solveBallOutputCheck 10 1 solveBallTab321 solveBallNodeOut321 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab322 : ℕ := kernel_nat% (solveBallGroup 10 2)

/-- At the node `2` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node322 : solveBallRowsCheck 10 2 solveBallTab322 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut322 : ℕ :=
  kernel_nat% (solveBallBlock 10 2 solveBallTab322)

/-- At the node `2` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node322 :
    solveBallOutputCheck 10 2 solveBallTab322 solveBallNodeOut322 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab323 : ℕ := kernel_nat% (solveBallGroup 10 3)

/-- At the node `3` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node323 : solveBallRowsCheck 10 3 solveBallTab323 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut323 : ℕ :=
  kernel_nat% (solveBallBlock 10 3 solveBallTab323)

/-- At the node `3` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node323 :
    solveBallOutputCheck 10 3 solveBallTab323 solveBallNodeOut323 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab324 : ℕ := kernel_nat% (solveBallGroup 10 4)

/-- At the node `4` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node324 : solveBallRowsCheck 10 4 solveBallTab324 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut324 : ℕ :=
  kernel_nat% (solveBallBlock 10 4 solveBallTab324)

/-- At the node `4` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node324 :
    solveBallOutputCheck 10 4 solveBallTab324 solveBallNodeOut324 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab325 : ℕ := kernel_nat% (solveBallGroup 10 5)

/-- At the node `5` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node325 : solveBallRowsCheck 10 5 solveBallTab325 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut325 : ℕ :=
  kernel_nat% (solveBallBlock 10 5 solveBallTab325)

/-- At the node `5` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node325 :
    solveBallOutputCheck 10 5 solveBallTab325 solveBallNodeOut325 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab326 : ℕ := kernel_nat% (solveBallGroup 10 6)

/-- At the node `6` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node326 : solveBallRowsCheck 10 6 solveBallTab326 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut326 : ℕ :=
  kernel_nat% (solveBallBlock 10 6 solveBallTab326)

/-- At the node `6` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node326 :
    solveBallOutputCheck 10 6 solveBallTab326 solveBallNodeOut326 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab327 : ℕ := kernel_nat% (solveBallGroup 10 7)

/-- At the node `7` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node327 : solveBallRowsCheck 10 7 solveBallTab327 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut327 : ℕ :=
  kernel_nat% (solveBallBlock 10 7 solveBallTab327)

/-- At the node `7` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node327 :
    solveBallOutputCheck 10 7 solveBallTab327 solveBallNodeOut327 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
