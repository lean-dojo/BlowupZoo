/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes74

/-!
# The nodes 16 to 23 of the panel 21 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `21`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `74` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 21 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab688 : ℕ := kernel_nat% (solveBallGroup 21 16)

/-- At the node `16` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node688 : solveBallRowsCheck 21 16 solveBallTab688 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut688 : ℕ :=
  kernel_nat% (solveBallBlock 21 16 solveBallTab688)

/-- At the node `16` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node688 :
    solveBallOutputCheck 21 16 solveBallTab688 solveBallNodeOut688 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab689 : ℕ := kernel_nat% (solveBallGroup 21 17)

/-- At the node `17` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node689 : solveBallRowsCheck 21 17 solveBallTab689 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut689 : ℕ :=
  kernel_nat% (solveBallBlock 21 17 solveBallTab689)

/-- At the node `17` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node689 :
    solveBallOutputCheck 21 17 solveBallTab689 solveBallNodeOut689 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab690 : ℕ := kernel_nat% (solveBallGroup 21 18)

/-- At the node `18` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node690 : solveBallRowsCheck 21 18 solveBallTab690 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut690 : ℕ :=
  kernel_nat% (solveBallBlock 21 18 solveBallTab690)

/-- At the node `18` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node690 :
    solveBallOutputCheck 21 18 solveBallTab690 solveBallNodeOut690 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab691 : ℕ := kernel_nat% (solveBallGroup 21 19)

/-- At the node `19` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node691 : solveBallRowsCheck 21 19 solveBallTab691 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut691 : ℕ :=
  kernel_nat% (solveBallBlock 21 19 solveBallTab691)

/-- At the node `19` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node691 :
    solveBallOutputCheck 21 19 solveBallTab691 solveBallNodeOut691 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab692 : ℕ := kernel_nat% (solveBallGroup 21 20)

/-- At the node `20` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node692 : solveBallRowsCheck 21 20 solveBallTab692 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut692 : ℕ :=
  kernel_nat% (solveBallBlock 21 20 solveBallTab692)

/-- At the node `20` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node692 :
    solveBallOutputCheck 21 20 solveBallTab692 solveBallNodeOut692 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab693 : ℕ := kernel_nat% (solveBallGroup 21 21)

/-- At the node `21` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node693 : solveBallRowsCheck 21 21 solveBallTab693 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut693 : ℕ :=
  kernel_nat% (solveBallBlock 21 21 solveBallTab693)

/-- At the node `21` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node693 :
    solveBallOutputCheck 21 21 solveBallTab693 solveBallNodeOut693 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab694 : ℕ := kernel_nat% (solveBallGroup 21 22)

/-- At the node `22` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node694 : solveBallRowsCheck 21 22 solveBallTab694 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut694 : ℕ :=
  kernel_nat% (solveBallBlock 21 22 solveBallTab694)

/-- At the node `22` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node694 :
    solveBallOutputCheck 21 22 solveBallTab694 solveBallNodeOut694 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab695 : ℕ := kernel_nat% (solveBallGroup 21 23)

/-- At the node `23` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node695 : solveBallRowsCheck 21 23 solveBallTab695 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut695 : ℕ :=
  kernel_nat% (solveBallBlock 21 23 solveBallTab695)

/-- At the node `23` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node695 :
    solveBallOutputCheck 21 23 solveBallTab695 solveBallNodeOut695 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
