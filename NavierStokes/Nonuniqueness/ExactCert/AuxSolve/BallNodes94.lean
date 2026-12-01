/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes82

/-!
# The nodes 16 to 23 of the panel 23 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `23`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `82` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 23 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab752 : ℕ := kernel_nat% (solveBallGroup 23 16)

/-- At the node `16` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node752 : solveBallRowsCheck 23 16 solveBallTab752 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut752 : ℕ :=
  kernel_nat% (solveBallBlock 23 16 solveBallTab752)

/-- At the node `16` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node752 :
    solveBallOutputCheck 23 16 solveBallTab752 solveBallNodeOut752 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab753 : ℕ := kernel_nat% (solveBallGroup 23 17)

/-- At the node `17` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node753 : solveBallRowsCheck 23 17 solveBallTab753 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut753 : ℕ :=
  kernel_nat% (solveBallBlock 23 17 solveBallTab753)

/-- At the node `17` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node753 :
    solveBallOutputCheck 23 17 solveBallTab753 solveBallNodeOut753 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab754 : ℕ := kernel_nat% (solveBallGroup 23 18)

/-- At the node `18` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node754 : solveBallRowsCheck 23 18 solveBallTab754 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut754 : ℕ :=
  kernel_nat% (solveBallBlock 23 18 solveBallTab754)

/-- At the node `18` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node754 :
    solveBallOutputCheck 23 18 solveBallTab754 solveBallNodeOut754 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab755 : ℕ := kernel_nat% (solveBallGroup 23 19)

/-- At the node `19` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node755 : solveBallRowsCheck 23 19 solveBallTab755 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut755 : ℕ :=
  kernel_nat% (solveBallBlock 23 19 solveBallTab755)

/-- At the node `19` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node755 :
    solveBallOutputCheck 23 19 solveBallTab755 solveBallNodeOut755 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab756 : ℕ := kernel_nat% (solveBallGroup 23 20)

/-- At the node `20` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node756 : solveBallRowsCheck 23 20 solveBallTab756 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut756 : ℕ :=
  kernel_nat% (solveBallBlock 23 20 solveBallTab756)

/-- At the node `20` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node756 :
    solveBallOutputCheck 23 20 solveBallTab756 solveBallNodeOut756 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab757 : ℕ := kernel_nat% (solveBallGroup 23 21)

/-- At the node `21` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node757 : solveBallRowsCheck 23 21 solveBallTab757 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut757 : ℕ :=
  kernel_nat% (solveBallBlock 23 21 solveBallTab757)

/-- At the node `21` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node757 :
    solveBallOutputCheck 23 21 solveBallTab757 solveBallNodeOut757 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab758 : ℕ := kernel_nat% (solveBallGroup 23 22)

/-- At the node `22` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node758 : solveBallRowsCheck 23 22 solveBallTab758 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut758 : ℕ :=
  kernel_nat% (solveBallBlock 23 22 solveBallTab758)

/-- At the node `22` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node758 :
    solveBallOutputCheck 23 22 solveBallTab758 solveBallNodeOut758 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab759 : ℕ := kernel_nat% (solveBallGroup 23 23)

/-- At the node `23` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node759 : solveBallRowsCheck 23 23 solveBallTab759 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut759 : ℕ :=
  kernel_nat% (solveBallBlock 23 23 solveBallTab759)

/-- At the node `23` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node759 :
    solveBallOutputCheck 23 23 solveBallTab759 solveBallNodeOut759 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
