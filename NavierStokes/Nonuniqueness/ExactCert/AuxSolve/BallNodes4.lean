/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The nodes 0 to 7 of the panel 1 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `1`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.

## Main results

For each node `n = 32 · 1 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab32 : ℕ := kernel_nat% (solveBallGroup 1 0)

/-- At the node `0` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node32 : solveBallRowsCheck 1 0 solveBallTab32 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut32 : ℕ :=
  kernel_nat% (solveBallBlock 1 0 solveBallTab32)

/-- At the node `0` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node32 :
    solveBallOutputCheck 1 0 solveBallTab32 solveBallNodeOut32 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab33 : ℕ := kernel_nat% (solveBallGroup 1 1)

/-- At the node `1` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node33 : solveBallRowsCheck 1 1 solveBallTab33 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut33 : ℕ :=
  kernel_nat% (solveBallBlock 1 1 solveBallTab33)

/-- At the node `1` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node33 :
    solveBallOutputCheck 1 1 solveBallTab33 solveBallNodeOut33 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab34 : ℕ := kernel_nat% (solveBallGroup 1 2)

/-- At the node `2` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node34 : solveBallRowsCheck 1 2 solveBallTab34 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut34 : ℕ :=
  kernel_nat% (solveBallBlock 1 2 solveBallTab34)

/-- At the node `2` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node34 :
    solveBallOutputCheck 1 2 solveBallTab34 solveBallNodeOut34 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab35 : ℕ := kernel_nat% (solveBallGroup 1 3)

/-- At the node `3` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node35 : solveBallRowsCheck 1 3 solveBallTab35 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut35 : ℕ :=
  kernel_nat% (solveBallBlock 1 3 solveBallTab35)

/-- At the node `3` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node35 :
    solveBallOutputCheck 1 3 solveBallTab35 solveBallNodeOut35 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab36 : ℕ := kernel_nat% (solveBallGroup 1 4)

/-- At the node `4` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node36 : solveBallRowsCheck 1 4 solveBallTab36 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut36 : ℕ :=
  kernel_nat% (solveBallBlock 1 4 solveBallTab36)

/-- At the node `4` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node36 :
    solveBallOutputCheck 1 4 solveBallTab36 solveBallNodeOut36 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab37 : ℕ := kernel_nat% (solveBallGroup 1 5)

/-- At the node `5` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node37 : solveBallRowsCheck 1 5 solveBallTab37 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut37 : ℕ :=
  kernel_nat% (solveBallBlock 1 5 solveBallTab37)

/-- At the node `5` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node37 :
    solveBallOutputCheck 1 5 solveBallTab37 solveBallNodeOut37 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab38 : ℕ := kernel_nat% (solveBallGroup 1 6)

/-- At the node `6` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node38 : solveBallRowsCheck 1 6 solveBallTab38 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut38 : ℕ :=
  kernel_nat% (solveBallBlock 1 6 solveBallTab38)

/-- At the node `6` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node38 :
    solveBallOutputCheck 1 6 solveBallTab38 solveBallNodeOut38 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab39 : ℕ := kernel_nat% (solveBallGroup 1 7)

/-- At the node `7` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node39 : solveBallRowsCheck 1 7 solveBallTab39 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut39 : ℕ :=
  kernel_nat% (solveBallBlock 1 7 solveBallTab39)

/-- At the node `7` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node39 :
    solveBallOutputCheck 1 7 solveBallTab39 solveBallNodeOut39 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
