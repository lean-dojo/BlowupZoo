/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes52

/-!
# The nodes 0 to 7 of the panel 16 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `16`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `52` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 16 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab512 : ℕ := kernel_nat% (solveBallGroup 16 0)

/-- At the node `0` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node512 : solveBallRowsCheck 16 0 solveBallTab512 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut512 : ℕ :=
  kernel_nat% (solveBallBlock 16 0 solveBallTab512)

/-- At the node `0` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node512 :
    solveBallOutputCheck 16 0 solveBallTab512 solveBallNodeOut512 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab513 : ℕ := kernel_nat% (solveBallGroup 16 1)

/-- At the node `1` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node513 : solveBallRowsCheck 16 1 solveBallTab513 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut513 : ℕ :=
  kernel_nat% (solveBallBlock 16 1 solveBallTab513)

/-- At the node `1` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node513 :
    solveBallOutputCheck 16 1 solveBallTab513 solveBallNodeOut513 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab514 : ℕ := kernel_nat% (solveBallGroup 16 2)

/-- At the node `2` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node514 : solveBallRowsCheck 16 2 solveBallTab514 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut514 : ℕ :=
  kernel_nat% (solveBallBlock 16 2 solveBallTab514)

/-- At the node `2` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node514 :
    solveBallOutputCheck 16 2 solveBallTab514 solveBallNodeOut514 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab515 : ℕ := kernel_nat% (solveBallGroup 16 3)

/-- At the node `3` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node515 : solveBallRowsCheck 16 3 solveBallTab515 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut515 : ℕ :=
  kernel_nat% (solveBallBlock 16 3 solveBallTab515)

/-- At the node `3` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node515 :
    solveBallOutputCheck 16 3 solveBallTab515 solveBallNodeOut515 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab516 : ℕ := kernel_nat% (solveBallGroup 16 4)

/-- At the node `4` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node516 : solveBallRowsCheck 16 4 solveBallTab516 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut516 : ℕ :=
  kernel_nat% (solveBallBlock 16 4 solveBallTab516)

/-- At the node `4` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node516 :
    solveBallOutputCheck 16 4 solveBallTab516 solveBallNodeOut516 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab517 : ℕ := kernel_nat% (solveBallGroup 16 5)

/-- At the node `5` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node517 : solveBallRowsCheck 16 5 solveBallTab517 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut517 : ℕ :=
  kernel_nat% (solveBallBlock 16 5 solveBallTab517)

/-- At the node `5` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node517 :
    solveBallOutputCheck 16 5 solveBallTab517 solveBallNodeOut517 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab518 : ℕ := kernel_nat% (solveBallGroup 16 6)

/-- At the node `6` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node518 : solveBallRowsCheck 16 6 solveBallTab518 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut518 : ℕ :=
  kernel_nat% (solveBallBlock 16 6 solveBallTab518)

/-- At the node `6` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node518 :
    solveBallOutputCheck 16 6 solveBallTab518 solveBallNodeOut518 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab519 : ℕ := kernel_nat% (solveBallGroup 16 7)

/-- At the node `7` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node519 : solveBallRowsCheck 16 7 solveBallTab519 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut519 : ℕ :=
  kernel_nat% (solveBallBlock 16 7 solveBallTab519)

/-- At the node `7` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node519 :
    solveBallOutputCheck 16 7 solveBallTab519 solveBallNodeOut519 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
