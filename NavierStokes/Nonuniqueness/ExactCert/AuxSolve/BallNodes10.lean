/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The nodes 16 to 23 of the panel 2 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `2`?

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

For each node `n = 32 · 2 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `16` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab80 : ℕ := kernel_nat% (solveBallGroup 2 16)

/-- At the node `16` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node80 : solveBallRowsCheck 2 16 solveBallTab80 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut80 : ℕ :=
  kernel_nat% (solveBallBlock 2 16 solveBallTab80)

/-- At the node `16` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node80 :
    solveBallOutputCheck 2 16 solveBallTab80 solveBallNodeOut80 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab81 : ℕ := kernel_nat% (solveBallGroup 2 17)

/-- At the node `17` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node81 : solveBallRowsCheck 2 17 solveBallTab81 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut81 : ℕ :=
  kernel_nat% (solveBallBlock 2 17 solveBallTab81)

/-- At the node `17` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node81 :
    solveBallOutputCheck 2 17 solveBallTab81 solveBallNodeOut81 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab82 : ℕ := kernel_nat% (solveBallGroup 2 18)

/-- At the node `18` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node82 : solveBallRowsCheck 2 18 solveBallTab82 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut82 : ℕ :=
  kernel_nat% (solveBallBlock 2 18 solveBallTab82)

/-- At the node `18` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node82 :
    solveBallOutputCheck 2 18 solveBallTab82 solveBallNodeOut82 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab83 : ℕ := kernel_nat% (solveBallGroup 2 19)

/-- At the node `19` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node83 : solveBallRowsCheck 2 19 solveBallTab83 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut83 : ℕ :=
  kernel_nat% (solveBallBlock 2 19 solveBallTab83)

/-- At the node `19` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node83 :
    solveBallOutputCheck 2 19 solveBallTab83 solveBallNodeOut83 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab84 : ℕ := kernel_nat% (solveBallGroup 2 20)

/-- At the node `20` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node84 : solveBallRowsCheck 2 20 solveBallTab84 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut84 : ℕ :=
  kernel_nat% (solveBallBlock 2 20 solveBallTab84)

/-- At the node `20` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node84 :
    solveBallOutputCheck 2 20 solveBallTab84 solveBallNodeOut84 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab85 : ℕ := kernel_nat% (solveBallGroup 2 21)

/-- At the node `21` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node85 : solveBallRowsCheck 2 21 solveBallTab85 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut85 : ℕ :=
  kernel_nat% (solveBallBlock 2 21 solveBallTab85)

/-- At the node `21` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node85 :
    solveBallOutputCheck 2 21 solveBallTab85 solveBallNodeOut85 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab86 : ℕ := kernel_nat% (solveBallGroup 2 22)

/-- At the node `22` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node86 : solveBallRowsCheck 2 22 solveBallTab86 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut86 : ℕ :=
  kernel_nat% (solveBallBlock 2 22 solveBallTab86)

/-- At the node `22` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node86 :
    solveBallOutputCheck 2 22 solveBallTab86 solveBallNodeOut86 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab87 : ℕ := kernel_nat% (solveBallGroup 2 23)

/-- At the node `23` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node87 : solveBallRowsCheck 2 23 solveBallTab87 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut87 : ℕ :=
  kernel_nat% (solveBallBlock 2 23 solveBallTab87)

/-- At the node `23` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node87 :
    solveBallOutputCheck 2 23 solveBallTab87 solveBallNodeOut87 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
