/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes4

/-!
# The nodes 0 to 7 of the panel 4 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `4`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `4` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 4 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab128 : ℕ := kernel_nat% (solveBallGroup 4 0)

/-- At the node `0` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node128 : solveBallRowsCheck 4 0 solveBallTab128 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut128 : ℕ :=
  kernel_nat% (solveBallBlock 4 0 solveBallTab128)

/-- At the node `0` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node128 :
    solveBallOutputCheck 4 0 solveBallTab128 solveBallNodeOut128 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab129 : ℕ := kernel_nat% (solveBallGroup 4 1)

/-- At the node `1` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node129 : solveBallRowsCheck 4 1 solveBallTab129 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut129 : ℕ :=
  kernel_nat% (solveBallBlock 4 1 solveBallTab129)

/-- At the node `1` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node129 :
    solveBallOutputCheck 4 1 solveBallTab129 solveBallNodeOut129 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab130 : ℕ := kernel_nat% (solveBallGroup 4 2)

/-- At the node `2` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node130 : solveBallRowsCheck 4 2 solveBallTab130 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut130 : ℕ :=
  kernel_nat% (solveBallBlock 4 2 solveBallTab130)

/-- At the node `2` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node130 :
    solveBallOutputCheck 4 2 solveBallTab130 solveBallNodeOut130 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab131 : ℕ := kernel_nat% (solveBallGroup 4 3)

/-- At the node `3` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node131 : solveBallRowsCheck 4 3 solveBallTab131 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut131 : ℕ :=
  kernel_nat% (solveBallBlock 4 3 solveBallTab131)

/-- At the node `3` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node131 :
    solveBallOutputCheck 4 3 solveBallTab131 solveBallNodeOut131 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab132 : ℕ := kernel_nat% (solveBallGroup 4 4)

/-- At the node `4` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node132 : solveBallRowsCheck 4 4 solveBallTab132 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut132 : ℕ :=
  kernel_nat% (solveBallBlock 4 4 solveBallTab132)

/-- At the node `4` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node132 :
    solveBallOutputCheck 4 4 solveBallTab132 solveBallNodeOut132 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab133 : ℕ := kernel_nat% (solveBallGroup 4 5)

/-- At the node `5` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node133 : solveBallRowsCheck 4 5 solveBallTab133 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut133 : ℕ :=
  kernel_nat% (solveBallBlock 4 5 solveBallTab133)

/-- At the node `5` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node133 :
    solveBallOutputCheck 4 5 solveBallTab133 solveBallNodeOut133 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab134 : ℕ := kernel_nat% (solveBallGroup 4 6)

/-- At the node `6` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node134 : solveBallRowsCheck 4 6 solveBallTab134 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut134 : ℕ :=
  kernel_nat% (solveBallBlock 4 6 solveBallTab134)

/-- At the node `6` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node134 :
    solveBallOutputCheck 4 6 solveBallTab134 solveBallNodeOut134 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab135 : ℕ := kernel_nat% (solveBallGroup 4 7)

/-- At the node `7` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node135 : solveBallRowsCheck 4 7 solveBallTab135 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut135 : ℕ :=
  kernel_nat% (solveBallBlock 4 7 solveBallTab135)

/-- At the node `7` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node135 :
    solveBallOutputCheck 4 7 solveBallTab135 solveBallNodeOut135 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
