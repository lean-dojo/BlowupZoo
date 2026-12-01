/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes26

/-!
# The nodes 16 to 23 of the panel 9 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `9`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `26` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 9 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab304 : ℕ := kernel_nat% (solveBallGroup 9 16)

/-- At the node `16` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node304 : solveBallRowsCheck 9 16 solveBallTab304 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut304 : ℕ :=
  kernel_nat% (solveBallBlock 9 16 solveBallTab304)

/-- At the node `16` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node304 :
    solveBallOutputCheck 9 16 solveBallTab304 solveBallNodeOut304 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab305 : ℕ := kernel_nat% (solveBallGroup 9 17)

/-- At the node `17` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node305 : solveBallRowsCheck 9 17 solveBallTab305 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut305 : ℕ :=
  kernel_nat% (solveBallBlock 9 17 solveBallTab305)

/-- At the node `17` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node305 :
    solveBallOutputCheck 9 17 solveBallTab305 solveBallNodeOut305 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab306 : ℕ := kernel_nat% (solveBallGroup 9 18)

/-- At the node `18` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node306 : solveBallRowsCheck 9 18 solveBallTab306 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut306 : ℕ :=
  kernel_nat% (solveBallBlock 9 18 solveBallTab306)

/-- At the node `18` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node306 :
    solveBallOutputCheck 9 18 solveBallTab306 solveBallNodeOut306 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab307 : ℕ := kernel_nat% (solveBallGroup 9 19)

/-- At the node `19` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node307 : solveBallRowsCheck 9 19 solveBallTab307 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut307 : ℕ :=
  kernel_nat% (solveBallBlock 9 19 solveBallTab307)

/-- At the node `19` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node307 :
    solveBallOutputCheck 9 19 solveBallTab307 solveBallNodeOut307 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab308 : ℕ := kernel_nat% (solveBallGroup 9 20)

/-- At the node `20` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node308 : solveBallRowsCheck 9 20 solveBallTab308 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut308 : ℕ :=
  kernel_nat% (solveBallBlock 9 20 solveBallTab308)

/-- At the node `20` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node308 :
    solveBallOutputCheck 9 20 solveBallTab308 solveBallNodeOut308 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab309 : ℕ := kernel_nat% (solveBallGroup 9 21)

/-- At the node `21` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node309 : solveBallRowsCheck 9 21 solveBallTab309 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut309 : ℕ :=
  kernel_nat% (solveBallBlock 9 21 solveBallTab309)

/-- At the node `21` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node309 :
    solveBallOutputCheck 9 21 solveBallTab309 solveBallNodeOut309 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab310 : ℕ := kernel_nat% (solveBallGroup 9 22)

/-- At the node `22` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node310 : solveBallRowsCheck 9 22 solveBallTab310 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut310 : ℕ :=
  kernel_nat% (solveBallBlock 9 22 solveBallTab310)

/-- At the node `22` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node310 :
    solveBallOutputCheck 9 22 solveBallTab310 solveBallNodeOut310 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab311 : ℕ := kernel_nat% (solveBallGroup 9 23)

/-- At the node `23` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node311 : solveBallRowsCheck 9 23 solveBallTab311 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut311 : ℕ :=
  kernel_nat% (solveBallBlock 9 23 solveBallTab311)

/-- At the node `23` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node311 :
    solveBallOutputCheck 9 23 solveBallTab311 solveBallNodeOut311 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
