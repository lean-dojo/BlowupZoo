/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes29

/-!
# The nodes 8 to 15 of the panel 10 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `29` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 10 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab328 : ℕ := kernel_nat% (solveBallGroup 10 8)

/-- At the node `8` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node328 : solveBallRowsCheck 10 8 solveBallTab328 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut328 : ℕ :=
  kernel_nat% (solveBallBlock 10 8 solveBallTab328)

/-- At the node `8` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node328 :
    solveBallOutputCheck 10 8 solveBallTab328 solveBallNodeOut328 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab329 : ℕ := kernel_nat% (solveBallGroup 10 9)

/-- At the node `9` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node329 : solveBallRowsCheck 10 9 solveBallTab329 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut329 : ℕ :=
  kernel_nat% (solveBallBlock 10 9 solveBallTab329)

/-- At the node `9` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node329 :
    solveBallOutputCheck 10 9 solveBallTab329 solveBallNodeOut329 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab330 : ℕ := kernel_nat% (solveBallGroup 10 10)

/-- At the node `10` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node330 : solveBallRowsCheck 10 10 solveBallTab330 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut330 : ℕ :=
  kernel_nat% (solveBallBlock 10 10 solveBallTab330)

/-- At the node `10` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node330 :
    solveBallOutputCheck 10 10 solveBallTab330 solveBallNodeOut330 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab331 : ℕ := kernel_nat% (solveBallGroup 10 11)

/-- At the node `11` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node331 : solveBallRowsCheck 10 11 solveBallTab331 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut331 : ℕ :=
  kernel_nat% (solveBallBlock 10 11 solveBallTab331)

/-- At the node `11` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node331 :
    solveBallOutputCheck 10 11 solveBallTab331 solveBallNodeOut331 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab332 : ℕ := kernel_nat% (solveBallGroup 10 12)

/-- At the node `12` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node332 : solveBallRowsCheck 10 12 solveBallTab332 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut332 : ℕ :=
  kernel_nat% (solveBallBlock 10 12 solveBallTab332)

/-- At the node `12` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node332 :
    solveBallOutputCheck 10 12 solveBallTab332 solveBallNodeOut332 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab333 : ℕ := kernel_nat% (solveBallGroup 10 13)

/-- At the node `13` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node333 : solveBallRowsCheck 10 13 solveBallTab333 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut333 : ℕ :=
  kernel_nat% (solveBallBlock 10 13 solveBallTab333)

/-- At the node `13` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node333 :
    solveBallOutputCheck 10 13 solveBallTab333 solveBallNodeOut333 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab334 : ℕ := kernel_nat% (solveBallGroup 10 14)

/-- At the node `14` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node334 : solveBallRowsCheck 10 14 solveBallTab334 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut334 : ℕ :=
  kernel_nat% (solveBallBlock 10 14 solveBallTab334)

/-- At the node `14` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node334 :
    solveBallOutputCheck 10 14 solveBallTab334 solveBallNodeOut334 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab335 : ℕ := kernel_nat% (solveBallGroup 10 15)

/-- At the node `15` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node335 : solveBallRowsCheck 10 15 solveBallTab335 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut335 : ℕ :=
  kernel_nat% (solveBallBlock 10 15 solveBallTab335)

/-- At the node `15` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node335 :
    solveBallOutputCheck 10 15 solveBallTab335 solveBallNodeOut335 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
