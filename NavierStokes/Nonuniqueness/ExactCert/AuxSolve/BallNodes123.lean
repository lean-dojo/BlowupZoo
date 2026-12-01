/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes111

/-!
# The nodes 24 to 31 of the panel 30 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `30`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `111` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 30 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab984 : ℕ := kernel_nat% (solveBallGroup 30 24)

/-- At the node `24` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node984 : solveBallRowsCheck 30 24 solveBallTab984 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut984 : ℕ :=
  kernel_nat% (solveBallBlock 30 24 solveBallTab984)

/-- At the node `24` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node984 :
    solveBallOutputCheck 30 24 solveBallTab984 solveBallNodeOut984 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab985 : ℕ := kernel_nat% (solveBallGroup 30 25)

/-- At the node `25` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node985 : solveBallRowsCheck 30 25 solveBallTab985 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut985 : ℕ :=
  kernel_nat% (solveBallBlock 30 25 solveBallTab985)

/-- At the node `25` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node985 :
    solveBallOutputCheck 30 25 solveBallTab985 solveBallNodeOut985 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab986 : ℕ := kernel_nat% (solveBallGroup 30 26)

/-- At the node `26` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node986 : solveBallRowsCheck 30 26 solveBallTab986 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut986 : ℕ :=
  kernel_nat% (solveBallBlock 30 26 solveBallTab986)

/-- At the node `26` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node986 :
    solveBallOutputCheck 30 26 solveBallTab986 solveBallNodeOut986 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab987 : ℕ := kernel_nat% (solveBallGroup 30 27)

/-- At the node `27` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node987 : solveBallRowsCheck 30 27 solveBallTab987 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut987 : ℕ :=
  kernel_nat% (solveBallBlock 30 27 solveBallTab987)

/-- At the node `27` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node987 :
    solveBallOutputCheck 30 27 solveBallTab987 solveBallNodeOut987 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab988 : ℕ := kernel_nat% (solveBallGroup 30 28)

/-- At the node `28` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node988 : solveBallRowsCheck 30 28 solveBallTab988 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut988 : ℕ :=
  kernel_nat% (solveBallBlock 30 28 solveBallTab988)

/-- At the node `28` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node988 :
    solveBallOutputCheck 30 28 solveBallTab988 solveBallNodeOut988 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab989 : ℕ := kernel_nat% (solveBallGroup 30 29)

/-- At the node `29` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node989 : solveBallRowsCheck 30 29 solveBallTab989 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut989 : ℕ :=
  kernel_nat% (solveBallBlock 30 29 solveBallTab989)

/-- At the node `29` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node989 :
    solveBallOutputCheck 30 29 solveBallTab989 solveBallNodeOut989 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab990 : ℕ := kernel_nat% (solveBallGroup 30 30)

/-- At the node `30` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node990 : solveBallRowsCheck 30 30 solveBallTab990 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut990 : ℕ :=
  kernel_nat% (solveBallBlock 30 30 solveBallTab990)

/-- At the node `30` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node990 :
    solveBallOutputCheck 30 30 solveBallTab990 solveBallNodeOut990 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab991 : ℕ := kernel_nat% (solveBallGroup 30 31)

/-- At the node `31` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node991 : solveBallRowsCheck 30 31 solveBallTab991 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut991 : ℕ :=
  kernel_nat% (solveBallBlock 30 31 solveBallTab991)

/-- At the node `31` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node991 :
    solveBallOutputCheck 30 31 solveBallTab991 solveBallNodeOut991 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
