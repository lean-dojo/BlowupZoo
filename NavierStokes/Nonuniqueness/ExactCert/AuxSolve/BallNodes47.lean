/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes35

/-!
# The nodes 24 to 31 of the panel 11 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `35` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 11 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `24` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab376 : ℕ := kernel_nat% (solveBallGroup 11 24)

/-- At the node `24` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node376 : solveBallRowsCheck 11 24 solveBallTab376 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut376 : ℕ :=
  kernel_nat% (solveBallBlock 11 24 solveBallTab376)

/-- At the node `24` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node376 :
    solveBallOutputCheck 11 24 solveBallTab376 solveBallNodeOut376 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab377 : ℕ := kernel_nat% (solveBallGroup 11 25)

/-- At the node `25` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node377 : solveBallRowsCheck 11 25 solveBallTab377 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut377 : ℕ :=
  kernel_nat% (solveBallBlock 11 25 solveBallTab377)

/-- At the node `25` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node377 :
    solveBallOutputCheck 11 25 solveBallTab377 solveBallNodeOut377 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab378 : ℕ := kernel_nat% (solveBallGroup 11 26)

/-- At the node `26` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node378 : solveBallRowsCheck 11 26 solveBallTab378 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut378 : ℕ :=
  kernel_nat% (solveBallBlock 11 26 solveBallTab378)

/-- At the node `26` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node378 :
    solveBallOutputCheck 11 26 solveBallTab378 solveBallNodeOut378 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab379 : ℕ := kernel_nat% (solveBallGroup 11 27)

/-- At the node `27` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node379 : solveBallRowsCheck 11 27 solveBallTab379 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut379 : ℕ :=
  kernel_nat% (solveBallBlock 11 27 solveBallTab379)

/-- At the node `27` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node379 :
    solveBallOutputCheck 11 27 solveBallTab379 solveBallNodeOut379 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab380 : ℕ := kernel_nat% (solveBallGroup 11 28)

/-- At the node `28` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node380 : solveBallRowsCheck 11 28 solveBallTab380 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut380 : ℕ :=
  kernel_nat% (solveBallBlock 11 28 solveBallTab380)

/-- At the node `28` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node380 :
    solveBallOutputCheck 11 28 solveBallTab380 solveBallNodeOut380 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab381 : ℕ := kernel_nat% (solveBallGroup 11 29)

/-- At the node `29` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node381 : solveBallRowsCheck 11 29 solveBallTab381 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut381 : ℕ :=
  kernel_nat% (solveBallBlock 11 29 solveBallTab381)

/-- At the node `29` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node381 :
    solveBallOutputCheck 11 29 solveBallTab381 solveBallNodeOut381 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab382 : ℕ := kernel_nat% (solveBallGroup 11 30)

/-- At the node `30` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node382 : solveBallRowsCheck 11 30 solveBallTab382 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut382 : ℕ :=
  kernel_nat% (solveBallBlock 11 30 solveBallTab382)

/-- At the node `30` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node382 :
    solveBallOutputCheck 11 30 solveBallTab382 solveBallNodeOut382 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab383 : ℕ := kernel_nat% (solveBallGroup 11 31)

/-- At the node `31` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node383 : solveBallRowsCheck 11 31 solveBallTab383 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut383 : ℕ :=
  kernel_nat% (solveBallBlock 11 31 solveBallTab383)

/-- At the node `31` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node383 :
    solveBallOutputCheck 11 31 solveBallTab383 solveBallNodeOut383 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
