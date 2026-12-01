/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The nodes 24 to 31 of the panel 0 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `0`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.

## Main results

For each node `n = 32 · 0 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab24 : ℕ := kernel_nat% (solveBallGroup 0 24)

/-- At the node `24` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node24 : solveBallRowsCheck 0 24 solveBallTab24 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut24 : ℕ :=
  kernel_nat% (solveBallBlock 0 24 solveBallTab24)

/-- At the node `24` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node24 :
    solveBallOutputCheck 0 24 solveBallTab24 solveBallNodeOut24 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab25 : ℕ := kernel_nat% (solveBallGroup 0 25)

/-- At the node `25` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node25 : solveBallRowsCheck 0 25 solveBallTab25 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut25 : ℕ :=
  kernel_nat% (solveBallBlock 0 25 solveBallTab25)

/-- At the node `25` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node25 :
    solveBallOutputCheck 0 25 solveBallTab25 solveBallNodeOut25 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab26 : ℕ := kernel_nat% (solveBallGroup 0 26)

/-- At the node `26` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node26 : solveBallRowsCheck 0 26 solveBallTab26 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut26 : ℕ :=
  kernel_nat% (solveBallBlock 0 26 solveBallTab26)

/-- At the node `26` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node26 :
    solveBallOutputCheck 0 26 solveBallTab26 solveBallNodeOut26 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab27 : ℕ := kernel_nat% (solveBallGroup 0 27)

/-- At the node `27` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node27 : solveBallRowsCheck 0 27 solveBallTab27 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut27 : ℕ :=
  kernel_nat% (solveBallBlock 0 27 solveBallTab27)

/-- At the node `27` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node27 :
    solveBallOutputCheck 0 27 solveBallTab27 solveBallNodeOut27 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab28 : ℕ := kernel_nat% (solveBallGroup 0 28)

/-- At the node `28` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node28 : solveBallRowsCheck 0 28 solveBallTab28 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut28 : ℕ :=
  kernel_nat% (solveBallBlock 0 28 solveBallTab28)

/-- At the node `28` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node28 :
    solveBallOutputCheck 0 28 solveBallTab28 solveBallNodeOut28 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab29 : ℕ := kernel_nat% (solveBallGroup 0 29)

/-- At the node `29` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node29 : solveBallRowsCheck 0 29 solveBallTab29 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut29 : ℕ :=
  kernel_nat% (solveBallBlock 0 29 solveBallTab29)

/-- At the node `29` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node29 :
    solveBallOutputCheck 0 29 solveBallTab29 solveBallNodeOut29 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab30 : ℕ := kernel_nat% (solveBallGroup 0 30)

/-- At the node `30` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node30 : solveBallRowsCheck 0 30 solveBallTab30 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut30 : ℕ :=
  kernel_nat% (solveBallBlock 0 30 solveBallTab30)

/-- At the node `30` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node30 :
    solveBallOutputCheck 0 30 solveBallTab30 solveBallNodeOut30 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab31 : ℕ := kernel_nat% (solveBallGroup 0 31)

/-- At the node `31` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node31 : solveBallRowsCheck 0 31 solveBallTab31 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut31 : ℕ :=
  kernel_nat% (solveBallBlock 0 31 solveBallTab31)

/-- At the node `31` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node31 :
    solveBallOutputCheck 0 31 solveBallTab31 solveBallNodeOut31 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
