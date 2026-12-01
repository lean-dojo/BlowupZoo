/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes36

/-!
# The nodes 0 to 7 of the panel 12 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `12`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `36` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 12 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab384 : ℕ := kernel_nat% (solveBallGroup 12 0)

/-- At the node `0` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node384 : solveBallRowsCheck 12 0 solveBallTab384 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut384 : ℕ :=
  kernel_nat% (solveBallBlock 12 0 solveBallTab384)

/-- At the node `0` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node384 :
    solveBallOutputCheck 12 0 solveBallTab384 solveBallNodeOut384 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab385 : ℕ := kernel_nat% (solveBallGroup 12 1)

/-- At the node `1` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node385 : solveBallRowsCheck 12 1 solveBallTab385 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut385 : ℕ :=
  kernel_nat% (solveBallBlock 12 1 solveBallTab385)

/-- At the node `1` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node385 :
    solveBallOutputCheck 12 1 solveBallTab385 solveBallNodeOut385 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab386 : ℕ := kernel_nat% (solveBallGroup 12 2)

/-- At the node `2` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node386 : solveBallRowsCheck 12 2 solveBallTab386 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut386 : ℕ :=
  kernel_nat% (solveBallBlock 12 2 solveBallTab386)

/-- At the node `2` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node386 :
    solveBallOutputCheck 12 2 solveBallTab386 solveBallNodeOut386 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab387 : ℕ := kernel_nat% (solveBallGroup 12 3)

/-- At the node `3` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node387 : solveBallRowsCheck 12 3 solveBallTab387 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut387 : ℕ :=
  kernel_nat% (solveBallBlock 12 3 solveBallTab387)

/-- At the node `3` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node387 :
    solveBallOutputCheck 12 3 solveBallTab387 solveBallNodeOut387 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab388 : ℕ := kernel_nat% (solveBallGroup 12 4)

/-- At the node `4` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node388 : solveBallRowsCheck 12 4 solveBallTab388 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut388 : ℕ :=
  kernel_nat% (solveBallBlock 12 4 solveBallTab388)

/-- At the node `4` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node388 :
    solveBallOutputCheck 12 4 solveBallTab388 solveBallNodeOut388 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab389 : ℕ := kernel_nat% (solveBallGroup 12 5)

/-- At the node `5` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node389 : solveBallRowsCheck 12 5 solveBallTab389 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut389 : ℕ :=
  kernel_nat% (solveBallBlock 12 5 solveBallTab389)

/-- At the node `5` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node389 :
    solveBallOutputCheck 12 5 solveBallTab389 solveBallNodeOut389 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab390 : ℕ := kernel_nat% (solveBallGroup 12 6)

/-- At the node `6` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node390 : solveBallRowsCheck 12 6 solveBallTab390 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut390 : ℕ :=
  kernel_nat% (solveBallBlock 12 6 solveBallTab390)

/-- At the node `6` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node390 :
    solveBallOutputCheck 12 6 solveBallTab390 solveBallNodeOut390 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `12`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab391 : ℕ := kernel_nat% (solveBallGroup 12 7)

/-- At the node `7` of the panel `12` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node391 : solveBallRowsCheck 12 7 solveBallTab391 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `12` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut391 : ℕ :=
  kernel_nat% (solveBallBlock 12 7 solveBallTab391)

/-- At the node `7` of the panel `12` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node391 :
    solveBallOutputCheck 12 7 solveBallTab391 solveBallNodeOut391 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
