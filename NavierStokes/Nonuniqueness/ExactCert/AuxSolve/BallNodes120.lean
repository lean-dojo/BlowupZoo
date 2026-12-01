/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes108

/-!
# The nodes 0 to 7 of the panel 30 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `30`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `108` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 30 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab960 : ℕ := kernel_nat% (solveBallGroup 30 0)

/-- At the node `0` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node960 : solveBallRowsCheck 30 0 solveBallTab960 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut960 : ℕ :=
  kernel_nat% (solveBallBlock 30 0 solveBallTab960)

/-- At the node `0` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node960 :
    solveBallOutputCheck 30 0 solveBallTab960 solveBallNodeOut960 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab961 : ℕ := kernel_nat% (solveBallGroup 30 1)

/-- At the node `1` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node961 : solveBallRowsCheck 30 1 solveBallTab961 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut961 : ℕ :=
  kernel_nat% (solveBallBlock 30 1 solveBallTab961)

/-- At the node `1` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node961 :
    solveBallOutputCheck 30 1 solveBallTab961 solveBallNodeOut961 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab962 : ℕ := kernel_nat% (solveBallGroup 30 2)

/-- At the node `2` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node962 : solveBallRowsCheck 30 2 solveBallTab962 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut962 : ℕ :=
  kernel_nat% (solveBallBlock 30 2 solveBallTab962)

/-- At the node `2` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node962 :
    solveBallOutputCheck 30 2 solveBallTab962 solveBallNodeOut962 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab963 : ℕ := kernel_nat% (solveBallGroup 30 3)

/-- At the node `3` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node963 : solveBallRowsCheck 30 3 solveBallTab963 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut963 : ℕ :=
  kernel_nat% (solveBallBlock 30 3 solveBallTab963)

/-- At the node `3` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node963 :
    solveBallOutputCheck 30 3 solveBallTab963 solveBallNodeOut963 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab964 : ℕ := kernel_nat% (solveBallGroup 30 4)

/-- At the node `4` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node964 : solveBallRowsCheck 30 4 solveBallTab964 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut964 : ℕ :=
  kernel_nat% (solveBallBlock 30 4 solveBallTab964)

/-- At the node `4` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node964 :
    solveBallOutputCheck 30 4 solveBallTab964 solveBallNodeOut964 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab965 : ℕ := kernel_nat% (solveBallGroup 30 5)

/-- At the node `5` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node965 : solveBallRowsCheck 30 5 solveBallTab965 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut965 : ℕ :=
  kernel_nat% (solveBallBlock 30 5 solveBallTab965)

/-- At the node `5` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node965 :
    solveBallOutputCheck 30 5 solveBallTab965 solveBallNodeOut965 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab966 : ℕ := kernel_nat% (solveBallGroup 30 6)

/-- At the node `6` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node966 : solveBallRowsCheck 30 6 solveBallTab966 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut966 : ℕ :=
  kernel_nat% (solveBallBlock 30 6 solveBallTab966)

/-- At the node `6` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node966 :
    solveBallOutputCheck 30 6 solveBallTab966 solveBallNodeOut966 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab967 : ℕ := kernel_nat% (solveBallGroup 30 7)

/-- At the node `7` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node967 : solveBallRowsCheck 30 7 solveBallTab967 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut967 : ℕ :=
  kernel_nat% (solveBallBlock 30 7 solveBallTab967)

/-- At the node `7` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node967 :
    solveBallOutputCheck 30 7 solveBallTab967 solveBallNodeOut967 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
