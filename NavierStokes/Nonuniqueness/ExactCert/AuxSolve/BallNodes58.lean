/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes46

/-!
# The nodes 16 to 23 of the panel 14 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `46` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 14 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab464 : ℕ := kernel_nat% (solveBallGroup 14 16)

/-- At the node `16` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node464 : solveBallRowsCheck 14 16 solveBallTab464 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut464 : ℕ :=
  kernel_nat% (solveBallBlock 14 16 solveBallTab464)

/-- At the node `16` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node464 :
    solveBallOutputCheck 14 16 solveBallTab464 solveBallNodeOut464 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab465 : ℕ := kernel_nat% (solveBallGroup 14 17)

/-- At the node `17` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node465 : solveBallRowsCheck 14 17 solveBallTab465 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut465 : ℕ :=
  kernel_nat% (solveBallBlock 14 17 solveBallTab465)

/-- At the node `17` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node465 :
    solveBallOutputCheck 14 17 solveBallTab465 solveBallNodeOut465 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab466 : ℕ := kernel_nat% (solveBallGroup 14 18)

/-- At the node `18` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node466 : solveBallRowsCheck 14 18 solveBallTab466 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut466 : ℕ :=
  kernel_nat% (solveBallBlock 14 18 solveBallTab466)

/-- At the node `18` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node466 :
    solveBallOutputCheck 14 18 solveBallTab466 solveBallNodeOut466 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab467 : ℕ := kernel_nat% (solveBallGroup 14 19)

/-- At the node `19` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node467 : solveBallRowsCheck 14 19 solveBallTab467 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut467 : ℕ :=
  kernel_nat% (solveBallBlock 14 19 solveBallTab467)

/-- At the node `19` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node467 :
    solveBallOutputCheck 14 19 solveBallTab467 solveBallNodeOut467 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab468 : ℕ := kernel_nat% (solveBallGroup 14 20)

/-- At the node `20` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node468 : solveBallRowsCheck 14 20 solveBallTab468 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut468 : ℕ :=
  kernel_nat% (solveBallBlock 14 20 solveBallTab468)

/-- At the node `20` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node468 :
    solveBallOutputCheck 14 20 solveBallTab468 solveBallNodeOut468 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab469 : ℕ := kernel_nat% (solveBallGroup 14 21)

/-- At the node `21` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node469 : solveBallRowsCheck 14 21 solveBallTab469 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut469 : ℕ :=
  kernel_nat% (solveBallBlock 14 21 solveBallTab469)

/-- At the node `21` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node469 :
    solveBallOutputCheck 14 21 solveBallTab469 solveBallNodeOut469 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab470 : ℕ := kernel_nat% (solveBallGroup 14 22)

/-- At the node `22` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node470 : solveBallRowsCheck 14 22 solveBallTab470 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut470 : ℕ :=
  kernel_nat% (solveBallBlock 14 22 solveBallTab470)

/-- At the node `22` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node470 :
    solveBallOutputCheck 14 22 solveBallTab470 solveBallNodeOut470 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `14`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab471 : ℕ := kernel_nat% (solveBallGroup 14 23)

/-- At the node `23` of the panel `14` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node471 : solveBallRowsCheck 14 23 solveBallTab471 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `14` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut471 : ℕ :=
  kernel_nat% (solveBallBlock 14 23 solveBallTab471)

/-- At the node `23` of the panel `14` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node471 :
    solveBallOutputCheck 14 23 solveBallTab471 solveBallNodeOut471 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
