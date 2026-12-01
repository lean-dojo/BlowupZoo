/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes58

/-!
# The nodes 16 to 23 of the panel 17 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `17`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `58` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 17 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab560 : ℕ := kernel_nat% (solveBallGroup 17 16)

/-- At the node `16` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node560 : solveBallRowsCheck 17 16 solveBallTab560 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut560 : ℕ :=
  kernel_nat% (solveBallBlock 17 16 solveBallTab560)

/-- At the node `16` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node560 :
    solveBallOutputCheck 17 16 solveBallTab560 solveBallNodeOut560 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab561 : ℕ := kernel_nat% (solveBallGroup 17 17)

/-- At the node `17` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node561 : solveBallRowsCheck 17 17 solveBallTab561 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut561 : ℕ :=
  kernel_nat% (solveBallBlock 17 17 solveBallTab561)

/-- At the node `17` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node561 :
    solveBallOutputCheck 17 17 solveBallTab561 solveBallNodeOut561 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab562 : ℕ := kernel_nat% (solveBallGroup 17 18)

/-- At the node `18` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node562 : solveBallRowsCheck 17 18 solveBallTab562 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut562 : ℕ :=
  kernel_nat% (solveBallBlock 17 18 solveBallTab562)

/-- At the node `18` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node562 :
    solveBallOutputCheck 17 18 solveBallTab562 solveBallNodeOut562 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab563 : ℕ := kernel_nat% (solveBallGroup 17 19)

/-- At the node `19` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node563 : solveBallRowsCheck 17 19 solveBallTab563 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut563 : ℕ :=
  kernel_nat% (solveBallBlock 17 19 solveBallTab563)

/-- At the node `19` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node563 :
    solveBallOutputCheck 17 19 solveBallTab563 solveBallNodeOut563 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab564 : ℕ := kernel_nat% (solveBallGroup 17 20)

/-- At the node `20` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node564 : solveBallRowsCheck 17 20 solveBallTab564 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut564 : ℕ :=
  kernel_nat% (solveBallBlock 17 20 solveBallTab564)

/-- At the node `20` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node564 :
    solveBallOutputCheck 17 20 solveBallTab564 solveBallNodeOut564 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab565 : ℕ := kernel_nat% (solveBallGroup 17 21)

/-- At the node `21` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node565 : solveBallRowsCheck 17 21 solveBallTab565 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut565 : ℕ :=
  kernel_nat% (solveBallBlock 17 21 solveBallTab565)

/-- At the node `21` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node565 :
    solveBallOutputCheck 17 21 solveBallTab565 solveBallNodeOut565 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab566 : ℕ := kernel_nat% (solveBallGroup 17 22)

/-- At the node `22` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node566 : solveBallRowsCheck 17 22 solveBallTab566 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut566 : ℕ :=
  kernel_nat% (solveBallBlock 17 22 solveBallTab566)

/-- At the node `22` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node566 :
    solveBallOutputCheck 17 22 solveBallTab566 solveBallNodeOut566 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `17`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab567 : ℕ := kernel_nat% (solveBallGroup 17 23)

/-- At the node `23` of the panel `17` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node567 : solveBallRowsCheck 17 23 solveBallTab567 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `17` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut567 : ℕ :=
  kernel_nat% (solveBallBlock 17 23 solveBallTab567)

/-- At the node `23` of the panel `17` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node567 :
    solveBallOutputCheck 17 23 solveBallTab567 solveBallNodeOut567 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
