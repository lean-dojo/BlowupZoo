/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes45

/-!
# The nodes 8 to 15 of the panel 14 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `14`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `45` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 14 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab456 : ℕ := kernel_nat% (solveBallGroup 14 8)

/-- At the node `8` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node456 : solveBallRowsCheck 14 8 solveBallTab456 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut456 : ℕ :=
  kernel_nat% (solveBallBlock 14 8 solveBallTab456)

/-- At the node `8` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node456 :
    solveBallOutputCheck 14 8 solveBallTab456 solveBallNodeOut456 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab457 : ℕ := kernel_nat% (solveBallGroup 14 9)

/-- At the node `9` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node457 : solveBallRowsCheck 14 9 solveBallTab457 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut457 : ℕ :=
  kernel_nat% (solveBallBlock 14 9 solveBallTab457)

/-- At the node `9` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node457 :
    solveBallOutputCheck 14 9 solveBallTab457 solveBallNodeOut457 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab458 : ℕ := kernel_nat% (solveBallGroup 14 10)

/-- At the node `10` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node458 : solveBallRowsCheck 14 10 solveBallTab458 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut458 : ℕ :=
  kernel_nat% (solveBallBlock 14 10 solveBallTab458)

/-- At the node `10` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node458 :
    solveBallOutputCheck 14 10 solveBallTab458 solveBallNodeOut458 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab459 : ℕ := kernel_nat% (solveBallGroup 14 11)

/-- At the node `11` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node459 : solveBallRowsCheck 14 11 solveBallTab459 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut459 : ℕ :=
  kernel_nat% (solveBallBlock 14 11 solveBallTab459)

/-- At the node `11` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node459 :
    solveBallOutputCheck 14 11 solveBallTab459 solveBallNodeOut459 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab460 : ℕ := kernel_nat% (solveBallGroup 14 12)

/-- At the node `12` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node460 : solveBallRowsCheck 14 12 solveBallTab460 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut460 : ℕ :=
  kernel_nat% (solveBallBlock 14 12 solveBallTab460)

/-- At the node `12` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node460 :
    solveBallOutputCheck 14 12 solveBallTab460 solveBallNodeOut460 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab461 : ℕ := kernel_nat% (solveBallGroup 14 13)

/-- At the node `13` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node461 : solveBallRowsCheck 14 13 solveBallTab461 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut461 : ℕ :=
  kernel_nat% (solveBallBlock 14 13 solveBallTab461)

/-- At the node `13` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node461 :
    solveBallOutputCheck 14 13 solveBallTab461 solveBallNodeOut461 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab462 : ℕ := kernel_nat% (solveBallGroup 14 14)

/-- At the node `14` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node462 : solveBallRowsCheck 14 14 solveBallTab462 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut462 : ℕ :=
  kernel_nat% (solveBallBlock 14 14 solveBallTab462)

/-- At the node `14` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node462 :
    solveBallOutputCheck 14 14 solveBallTab462 solveBallNodeOut462 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab463 : ℕ := kernel_nat% (solveBallGroup 14 15)

/-- At the node `15` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node463 : solveBallRowsCheck 14 15 solveBallTab463 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut463 : ℕ :=
  kernel_nat% (solveBallBlock 14 15 solveBallTab463)

/-- At the node `15` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node463 :
    solveBallOutputCheck 14 15 solveBallTab463 solveBallNodeOut463 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
