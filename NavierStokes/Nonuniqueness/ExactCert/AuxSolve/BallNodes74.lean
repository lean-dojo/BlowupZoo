/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes62

/-!
# The nodes 16 to 23 of the panel 18 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `18`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `62` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 18 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab592 : ℕ := kernel_nat% (solveBallGroup 18 16)

/-- At the node `16` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node592 : solveBallRowsCheck 18 16 solveBallTab592 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut592 : ℕ :=
  kernel_nat% (solveBallBlock 18 16 solveBallTab592)

/-- At the node `16` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node592 :
    solveBallOutputCheck 18 16 solveBallTab592 solveBallNodeOut592 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab593 : ℕ := kernel_nat% (solveBallGroup 18 17)

/-- At the node `17` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node593 : solveBallRowsCheck 18 17 solveBallTab593 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut593 : ℕ :=
  kernel_nat% (solveBallBlock 18 17 solveBallTab593)

/-- At the node `17` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node593 :
    solveBallOutputCheck 18 17 solveBallTab593 solveBallNodeOut593 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab594 : ℕ := kernel_nat% (solveBallGroup 18 18)

/-- At the node `18` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node594 : solveBallRowsCheck 18 18 solveBallTab594 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut594 : ℕ :=
  kernel_nat% (solveBallBlock 18 18 solveBallTab594)

/-- At the node `18` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node594 :
    solveBallOutputCheck 18 18 solveBallTab594 solveBallNodeOut594 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab595 : ℕ := kernel_nat% (solveBallGroup 18 19)

/-- At the node `19` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node595 : solveBallRowsCheck 18 19 solveBallTab595 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut595 : ℕ :=
  kernel_nat% (solveBallBlock 18 19 solveBallTab595)

/-- At the node `19` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node595 :
    solveBallOutputCheck 18 19 solveBallTab595 solveBallNodeOut595 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab596 : ℕ := kernel_nat% (solveBallGroup 18 20)

/-- At the node `20` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node596 : solveBallRowsCheck 18 20 solveBallTab596 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut596 : ℕ :=
  kernel_nat% (solveBallBlock 18 20 solveBallTab596)

/-- At the node `20` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node596 :
    solveBallOutputCheck 18 20 solveBallTab596 solveBallNodeOut596 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab597 : ℕ := kernel_nat% (solveBallGroup 18 21)

/-- At the node `21` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node597 : solveBallRowsCheck 18 21 solveBallTab597 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut597 : ℕ :=
  kernel_nat% (solveBallBlock 18 21 solveBallTab597)

/-- At the node `21` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node597 :
    solveBallOutputCheck 18 21 solveBallTab597 solveBallNodeOut597 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab598 : ℕ := kernel_nat% (solveBallGroup 18 22)

/-- At the node `22` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node598 : solveBallRowsCheck 18 22 solveBallTab598 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut598 : ℕ :=
  kernel_nat% (solveBallBlock 18 22 solveBallTab598)

/-- At the node `22` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node598 :
    solveBallOutputCheck 18 22 solveBallTab598 solveBallNodeOut598 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab599 : ℕ := kernel_nat% (solveBallGroup 18 23)

/-- At the node `23` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node599 : solveBallRowsCheck 18 23 solveBallTab599 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut599 : ℕ :=
  kernel_nat% (solveBallBlock 18 23 solveBallTab599)

/-- At the node `23` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node599 :
    solveBallOutputCheck 18 23 solveBallTab599 solveBallNodeOut599 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
