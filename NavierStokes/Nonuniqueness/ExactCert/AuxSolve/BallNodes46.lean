/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes34

/-!
# The nodes 16 to 23 of the panel 11 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `11`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `34` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 11 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab368 : ℕ := kernel_nat% (solveBallGroup 11 16)

/-- At the node `16` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node368 : solveBallRowsCheck 11 16 solveBallTab368 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut368 : ℕ :=
  kernel_nat% (solveBallBlock 11 16 solveBallTab368)

/-- At the node `16` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node368 :
    solveBallOutputCheck 11 16 solveBallTab368 solveBallNodeOut368 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab369 : ℕ := kernel_nat% (solveBallGroup 11 17)

/-- At the node `17` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node369 : solveBallRowsCheck 11 17 solveBallTab369 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut369 : ℕ :=
  kernel_nat% (solveBallBlock 11 17 solveBallTab369)

/-- At the node `17` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node369 :
    solveBallOutputCheck 11 17 solveBallTab369 solveBallNodeOut369 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab370 : ℕ := kernel_nat% (solveBallGroup 11 18)

/-- At the node `18` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node370 : solveBallRowsCheck 11 18 solveBallTab370 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut370 : ℕ :=
  kernel_nat% (solveBallBlock 11 18 solveBallTab370)

/-- At the node `18` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node370 :
    solveBallOutputCheck 11 18 solveBallTab370 solveBallNodeOut370 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab371 : ℕ := kernel_nat% (solveBallGroup 11 19)

/-- At the node `19` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node371 : solveBallRowsCheck 11 19 solveBallTab371 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut371 : ℕ :=
  kernel_nat% (solveBallBlock 11 19 solveBallTab371)

/-- At the node `19` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node371 :
    solveBallOutputCheck 11 19 solveBallTab371 solveBallNodeOut371 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab372 : ℕ := kernel_nat% (solveBallGroup 11 20)

/-- At the node `20` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node372 : solveBallRowsCheck 11 20 solveBallTab372 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut372 : ℕ :=
  kernel_nat% (solveBallBlock 11 20 solveBallTab372)

/-- At the node `20` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node372 :
    solveBallOutputCheck 11 20 solveBallTab372 solveBallNodeOut372 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab373 : ℕ := kernel_nat% (solveBallGroup 11 21)

/-- At the node `21` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node373 : solveBallRowsCheck 11 21 solveBallTab373 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut373 : ℕ :=
  kernel_nat% (solveBallBlock 11 21 solveBallTab373)

/-- At the node `21` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node373 :
    solveBallOutputCheck 11 21 solveBallTab373 solveBallNodeOut373 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab374 : ℕ := kernel_nat% (solveBallGroup 11 22)

/-- At the node `22` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node374 : solveBallRowsCheck 11 22 solveBallTab374 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut374 : ℕ :=
  kernel_nat% (solveBallBlock 11 22 solveBallTab374)

/-- At the node `22` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node374 :
    solveBallOutputCheck 11 22 solveBallTab374 solveBallNodeOut374 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab375 : ℕ := kernel_nat% (solveBallGroup 11 23)

/-- At the node `23` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node375 : solveBallRowsCheck 11 23 solveBallTab375 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut375 : ℕ :=
  kernel_nat% (solveBallBlock 11 23 solveBallTab375)

/-- At the node `23` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node375 :
    solveBallOutputCheck 11 23 solveBallTab375 solveBallNodeOut375 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
