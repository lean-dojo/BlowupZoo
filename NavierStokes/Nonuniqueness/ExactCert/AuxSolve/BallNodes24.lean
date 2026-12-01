/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes12

/-!
# The nodes 0 to 7 of the panel 6 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `6`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `12` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 6 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab192 : ℕ := kernel_nat% (solveBallGroup 6 0)

/-- At the node `0` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node192 : solveBallRowsCheck 6 0 solveBallTab192 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut192 : ℕ :=
  kernel_nat% (solveBallBlock 6 0 solveBallTab192)

/-- At the node `0` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node192 :
    solveBallOutputCheck 6 0 solveBallTab192 solveBallNodeOut192 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab193 : ℕ := kernel_nat% (solveBallGroup 6 1)

/-- At the node `1` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node193 : solveBallRowsCheck 6 1 solveBallTab193 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut193 : ℕ :=
  kernel_nat% (solveBallBlock 6 1 solveBallTab193)

/-- At the node `1` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node193 :
    solveBallOutputCheck 6 1 solveBallTab193 solveBallNodeOut193 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab194 : ℕ := kernel_nat% (solveBallGroup 6 2)

/-- At the node `2` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node194 : solveBallRowsCheck 6 2 solveBallTab194 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut194 : ℕ :=
  kernel_nat% (solveBallBlock 6 2 solveBallTab194)

/-- At the node `2` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node194 :
    solveBallOutputCheck 6 2 solveBallTab194 solveBallNodeOut194 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab195 : ℕ := kernel_nat% (solveBallGroup 6 3)

/-- At the node `3` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node195 : solveBallRowsCheck 6 3 solveBallTab195 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut195 : ℕ :=
  kernel_nat% (solveBallBlock 6 3 solveBallTab195)

/-- At the node `3` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node195 :
    solveBallOutputCheck 6 3 solveBallTab195 solveBallNodeOut195 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab196 : ℕ := kernel_nat% (solveBallGroup 6 4)

/-- At the node `4` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node196 : solveBallRowsCheck 6 4 solveBallTab196 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut196 : ℕ :=
  kernel_nat% (solveBallBlock 6 4 solveBallTab196)

/-- At the node `4` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node196 :
    solveBallOutputCheck 6 4 solveBallTab196 solveBallNodeOut196 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab197 : ℕ := kernel_nat% (solveBallGroup 6 5)

/-- At the node `5` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node197 : solveBallRowsCheck 6 5 solveBallTab197 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut197 : ℕ :=
  kernel_nat% (solveBallBlock 6 5 solveBallTab197)

/-- At the node `5` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node197 :
    solveBallOutputCheck 6 5 solveBallTab197 solveBallNodeOut197 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab198 : ℕ := kernel_nat% (solveBallGroup 6 6)

/-- At the node `6` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node198 : solveBallRowsCheck 6 6 solveBallTab198 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut198 : ℕ :=
  kernel_nat% (solveBallBlock 6 6 solveBallTab198)

/-- At the node `6` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node198 :
    solveBallOutputCheck 6 6 solveBallTab198 solveBallNodeOut198 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab199 : ℕ := kernel_nat% (solveBallGroup 6 7)

/-- At the node `7` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node199 : solveBallRowsCheck 6 7 solveBallTab199 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut199 : ℕ :=
  kernel_nat% (solveBallBlock 6 7 solveBallTab199)

/-- At the node `7` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node199 :
    solveBallOutputCheck 6 7 solveBallTab199 solveBallNodeOut199 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
