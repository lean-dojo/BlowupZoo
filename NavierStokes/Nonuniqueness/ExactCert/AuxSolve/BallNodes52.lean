/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes40

/-!
# The nodes 0 to 7 of the panel 13 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `13`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `40` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 13 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab416 : ℕ := kernel_nat% (solveBallGroup 13 0)

/-- At the node `0` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node416 : solveBallRowsCheck 13 0 solveBallTab416 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut416 : ℕ :=
  kernel_nat% (solveBallBlock 13 0 solveBallTab416)

/-- At the node `0` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node416 :
    solveBallOutputCheck 13 0 solveBallTab416 solveBallNodeOut416 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab417 : ℕ := kernel_nat% (solveBallGroup 13 1)

/-- At the node `1` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node417 : solveBallRowsCheck 13 1 solveBallTab417 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut417 : ℕ :=
  kernel_nat% (solveBallBlock 13 1 solveBallTab417)

/-- At the node `1` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node417 :
    solveBallOutputCheck 13 1 solveBallTab417 solveBallNodeOut417 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab418 : ℕ := kernel_nat% (solveBallGroup 13 2)

/-- At the node `2` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node418 : solveBallRowsCheck 13 2 solveBallTab418 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut418 : ℕ :=
  kernel_nat% (solveBallBlock 13 2 solveBallTab418)

/-- At the node `2` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node418 :
    solveBallOutputCheck 13 2 solveBallTab418 solveBallNodeOut418 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab419 : ℕ := kernel_nat% (solveBallGroup 13 3)

/-- At the node `3` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node419 : solveBallRowsCheck 13 3 solveBallTab419 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut419 : ℕ :=
  kernel_nat% (solveBallBlock 13 3 solveBallTab419)

/-- At the node `3` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node419 :
    solveBallOutputCheck 13 3 solveBallTab419 solveBallNodeOut419 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab420 : ℕ := kernel_nat% (solveBallGroup 13 4)

/-- At the node `4` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node420 : solveBallRowsCheck 13 4 solveBallTab420 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut420 : ℕ :=
  kernel_nat% (solveBallBlock 13 4 solveBallTab420)

/-- At the node `4` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node420 :
    solveBallOutputCheck 13 4 solveBallTab420 solveBallNodeOut420 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab421 : ℕ := kernel_nat% (solveBallGroup 13 5)

/-- At the node `5` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node421 : solveBallRowsCheck 13 5 solveBallTab421 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut421 : ℕ :=
  kernel_nat% (solveBallBlock 13 5 solveBallTab421)

/-- At the node `5` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node421 :
    solveBallOutputCheck 13 5 solveBallTab421 solveBallNodeOut421 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab422 : ℕ := kernel_nat% (solveBallGroup 13 6)

/-- At the node `6` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node422 : solveBallRowsCheck 13 6 solveBallTab422 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut422 : ℕ :=
  kernel_nat% (solveBallBlock 13 6 solveBallTab422)

/-- At the node `6` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node422 :
    solveBallOutputCheck 13 6 solveBallTab422 solveBallNodeOut422 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab423 : ℕ := kernel_nat% (solveBallGroup 13 7)

/-- At the node `7` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node423 : solveBallRowsCheck 13 7 solveBallTab423 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut423 : ℕ :=
  kernel_nat% (solveBallBlock 13 7 solveBallTab423)

/-- At the node `7` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node423 :
    solveBallOutputCheck 13 7 solveBallTab423 solveBallNodeOut423 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
