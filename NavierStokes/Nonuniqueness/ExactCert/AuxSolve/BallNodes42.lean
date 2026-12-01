/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes30

/-!
# The nodes 16 to 23 of the panel 10 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `10`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `30` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 10 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab336 : ℕ := kernel_nat% (solveBallGroup 10 16)

/-- At the node `16` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node336 : solveBallRowsCheck 10 16 solveBallTab336 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut336 : ℕ :=
  kernel_nat% (solveBallBlock 10 16 solveBallTab336)

/-- At the node `16` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node336 :
    solveBallOutputCheck 10 16 solveBallTab336 solveBallNodeOut336 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab337 : ℕ := kernel_nat% (solveBallGroup 10 17)

/-- At the node `17` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node337 : solveBallRowsCheck 10 17 solveBallTab337 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut337 : ℕ :=
  kernel_nat% (solveBallBlock 10 17 solveBallTab337)

/-- At the node `17` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node337 :
    solveBallOutputCheck 10 17 solveBallTab337 solveBallNodeOut337 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab338 : ℕ := kernel_nat% (solveBallGroup 10 18)

/-- At the node `18` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node338 : solveBallRowsCheck 10 18 solveBallTab338 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut338 : ℕ :=
  kernel_nat% (solveBallBlock 10 18 solveBallTab338)

/-- At the node `18` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node338 :
    solveBallOutputCheck 10 18 solveBallTab338 solveBallNodeOut338 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab339 : ℕ := kernel_nat% (solveBallGroup 10 19)

/-- At the node `19` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node339 : solveBallRowsCheck 10 19 solveBallTab339 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut339 : ℕ :=
  kernel_nat% (solveBallBlock 10 19 solveBallTab339)

/-- At the node `19` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node339 :
    solveBallOutputCheck 10 19 solveBallTab339 solveBallNodeOut339 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab340 : ℕ := kernel_nat% (solveBallGroup 10 20)

/-- At the node `20` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node340 : solveBallRowsCheck 10 20 solveBallTab340 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut340 : ℕ :=
  kernel_nat% (solveBallBlock 10 20 solveBallTab340)

/-- At the node `20` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node340 :
    solveBallOutputCheck 10 20 solveBallTab340 solveBallNodeOut340 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab341 : ℕ := kernel_nat% (solveBallGroup 10 21)

/-- At the node `21` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node341 : solveBallRowsCheck 10 21 solveBallTab341 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut341 : ℕ :=
  kernel_nat% (solveBallBlock 10 21 solveBallTab341)

/-- At the node `21` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node341 :
    solveBallOutputCheck 10 21 solveBallTab341 solveBallNodeOut341 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab342 : ℕ := kernel_nat% (solveBallGroup 10 22)

/-- At the node `22` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node342 : solveBallRowsCheck 10 22 solveBallTab342 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut342 : ℕ :=
  kernel_nat% (solveBallBlock 10 22 solveBallTab342)

/-- At the node `22` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node342 :
    solveBallOutputCheck 10 22 solveBallTab342 solveBallNodeOut342 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `10`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab343 : ℕ := kernel_nat% (solveBallGroup 10 23)

/-- At the node `23` of the panel `10` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node343 : solveBallRowsCheck 10 23 solveBallTab343 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `10` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut343 : ℕ :=
  kernel_nat% (solveBallBlock 10 23 solveBallTab343)

/-- At the node `23` of the panel `10` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node343 :
    solveBallOutputCheck 10 23 solveBallTab343 solveBallNodeOut343 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
