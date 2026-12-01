/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes24

/-!
# The nodes 0 to 7 of the panel 9 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `9`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `24` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 9 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab288 : ℕ := kernel_nat% (solveBallGroup 9 0)

/-- At the node `0` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node288 : solveBallRowsCheck 9 0 solveBallTab288 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut288 : ℕ :=
  kernel_nat% (solveBallBlock 9 0 solveBallTab288)

/-- At the node `0` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node288 :
    solveBallOutputCheck 9 0 solveBallTab288 solveBallNodeOut288 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab289 : ℕ := kernel_nat% (solveBallGroup 9 1)

/-- At the node `1` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node289 : solveBallRowsCheck 9 1 solveBallTab289 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut289 : ℕ :=
  kernel_nat% (solveBallBlock 9 1 solveBallTab289)

/-- At the node `1` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node289 :
    solveBallOutputCheck 9 1 solveBallTab289 solveBallNodeOut289 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab290 : ℕ := kernel_nat% (solveBallGroup 9 2)

/-- At the node `2` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node290 : solveBallRowsCheck 9 2 solveBallTab290 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut290 : ℕ :=
  kernel_nat% (solveBallBlock 9 2 solveBallTab290)

/-- At the node `2` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node290 :
    solveBallOutputCheck 9 2 solveBallTab290 solveBallNodeOut290 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab291 : ℕ := kernel_nat% (solveBallGroup 9 3)

/-- At the node `3` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node291 : solveBallRowsCheck 9 3 solveBallTab291 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut291 : ℕ :=
  kernel_nat% (solveBallBlock 9 3 solveBallTab291)

/-- At the node `3` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node291 :
    solveBallOutputCheck 9 3 solveBallTab291 solveBallNodeOut291 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab292 : ℕ := kernel_nat% (solveBallGroup 9 4)

/-- At the node `4` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node292 : solveBallRowsCheck 9 4 solveBallTab292 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut292 : ℕ :=
  kernel_nat% (solveBallBlock 9 4 solveBallTab292)

/-- At the node `4` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node292 :
    solveBallOutputCheck 9 4 solveBallTab292 solveBallNodeOut292 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab293 : ℕ := kernel_nat% (solveBallGroup 9 5)

/-- At the node `5` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node293 : solveBallRowsCheck 9 5 solveBallTab293 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut293 : ℕ :=
  kernel_nat% (solveBallBlock 9 5 solveBallTab293)

/-- At the node `5` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node293 :
    solveBallOutputCheck 9 5 solveBallTab293 solveBallNodeOut293 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab294 : ℕ := kernel_nat% (solveBallGroup 9 6)

/-- At the node `6` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node294 : solveBallRowsCheck 9 6 solveBallTab294 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut294 : ℕ :=
  kernel_nat% (solveBallBlock 9 6 solveBallTab294)

/-- At the node `6` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node294 :
    solveBallOutputCheck 9 6 solveBallTab294 solveBallNodeOut294 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab295 : ℕ := kernel_nat% (solveBallGroup 9 7)

/-- At the node `7` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node295 : solveBallRowsCheck 9 7 solveBallTab295 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut295 : ℕ :=
  kernel_nat% (solveBallBlock 9 7 solveBallTab295)

/-- At the node `7` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node295 :
    solveBallOutputCheck 9 7 solveBallTab295 solveBallNodeOut295 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
